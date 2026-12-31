-- Reduction of PoincareConjecture.poincare_conjecture.variants.smooth_dimension_four.R1.H1.R1.H2.R1.H2.R1.H1
-- (Five-dimensional topological h-cobordism theorem):
-- (1) Unconditional deduction of SecondCountableTopology W (via finite coordinate-chart cover of
--     compact manifold W modeled on EuclideanHalfSpace 5) and SecondCountableTopology B (via
--     IsClosedEmbedding j : B -> W);
-- (2) Unconditional Urysohn metrization (TopologicalSpace.MetrizableSpace W, TopologicalSpace.MetrizableSpace A, TopologicalSpace.MetrizableSpace B)
--     from compact Hausdorff second-countable topology;
-- (3) Unconditional end-reversal symmetry (W ~=t A x I with ends swapped reduces via t -> 1 - t);
-- (4) Structural split by whether the boundary ends A and B are homeomorphic (Nonempty (A ~=t B)
--     vs not Nonempty (A ~=t B)).
--
-- Author: Xavier Butler (with AI research assistance).

import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H1_R1_H2_R1_H2_R1
import Mathlib.Topology.Metrizable.Urysohn

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H1_R1_H2_R1_H2_R1_H1_R1

open PoincareConjecture Metric Set Topology
open scoped Manifold ContinuousMap unitInterval Topology

section CompactMetrization

private lemma secondCountable_of_compact_charted
    {H W : Type*} [TopologicalSpace H] [SecondCountableTopology H]
    [TopologicalSpace W] [CompactSpace W] [ChartedSpace H W] :
    SecondCountableTopology W := by
  have hcov : (univ : Set W) ⊆ ⋃ w : W, (chartAt H w).source :=
    fun w _ => mem_iUnion.mpr ⟨w, mem_chart_source H w⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun w : W => (chartAt H w).source)
    (fun w : W => (chartAt H w).open_source) hcov
  have hchart_sc : ∀ w : W, SecondCountableTopology ((chartAt H w).source) :=
    fun w => (chartAt H w).toHomeomorphSourceTarget.isInducing.secondCountableTopology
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
      rcases mem_iUnion₂.mp (hs (mem_univ x)) with ⟨w, hws, hxw⟩
      have hpre_open : IsOpen ((Subtype.val : (chartAt H w).source → W) ⁻¹' O) :=
        hO.preimage continuous_subtype_val
      have hx_pre : (⟨x, hxw⟩ : (chartAt H w).source) ∈ (Subtype.val : (chartAt H w).source → W) ⁻¹' O := hx
      obtain ⟨U, hU_mem, hxU, hUO⟩ := (hBw_bas w).exists_subset_of_mem_open hx_pre hpre_open
      refine ⟨Subtype.val '' U, ?_, ⟨⟨x, hxw⟩, hxU, rfl⟩, image_subset_iff.mpr hUO⟩
      exact mem_iUnion₂.mpr ⟨w, hws, ⟨U, hU_mem, rfl⟩⟩
  exact ⟨⟨B, hB_cnt, hB_bas.eq_generateFrom⟩⟩

private def unitIntervalSymmHomeo : I ≃ₜ I where
  toFun := unitInterval.symm
  invFun := unitInterval.symm
  left_inv := unitInterval.symm_symm
  right_inv := unitInterval.symm_symm
  continuous_toFun := (continuous_const.sub continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_const.sub continuous_subtype_val).subtype_mk _

private lemma reverse_ends_product {A W : Type*} [TopologicalSpace A] [TopologicalSpace W]
    {i_range j_range : Set W}
    (hrev : ∃ Ψ : W ≃ₜ A × I, Ψ '' i_range = univ ×ˢ {1} ∧ Ψ '' j_range = univ ×ˢ {0}) :
    ∃ Ψ : W ≃ₜ A × I, Ψ '' i_range = univ ×ˢ {0} ∧ Ψ '' j_range = univ ×ˢ {1} := by
  obtain ⟨Ψ, h1, h0⟩ := hrev
  let flip : A × I ≃ₜ A × I := Homeomorph.prodCongr (Homeomorph.refl A) unitIntervalSymmHomeo
  have hcoe : (⇑(Ψ.trans flip) : W → A × I) = (⇑flip) ∘ (⇑Ψ) := rfl
  refine ⟨Ψ.trans flip, ?_, ?_⟩
  · rw [hcoe, image_comp, h1]
    ext ⟨a, t⟩
    constructor
    · rintro ⟨⟨a', t'⟩, ⟨_, ht'⟩, h⟩
      simp only [mem_singleton_iff] at ht'
      subst ht'
      have h2' : unitInterval.symm 1 = t := congrArg Prod.snd h
      refine ⟨trivial, ?_⟩
      simp only [mem_singleton_iff]
      rw [← h2', unitInterval.symm_one]
    · rintro ⟨_, ht⟩
      simp only [mem_singleton_iff] at ht
      subst ht
      refine ⟨(a, 1), ⟨trivial, rfl⟩, Prod.ext rfl unitInterval.symm_one⟩
  · rw [hcoe, image_comp, h0]
    ext ⟨a, t⟩
    constructor
    · rintro ⟨⟨a', t'⟩, ⟨_, ht'⟩, h⟩
      simp only [mem_singleton_iff] at ht'
      subst ht'
      have h2' : unitInterval.symm 0 = t := congrArg Prod.snd h
      refine ⟨trivial, ?_⟩
      simp only [mem_singleton_iff]
      rw [← h2', unitInterval.symm_zero]
    · rintro ⟨_, ht⟩
      simp only [mem_singleton_iff] at ht
      subst ht
      refine ⟨(a, 0), ⟨trivial, rfl⟩, Prod.ext rfl unitInterval.symm_zero⟩

end CompactMetrization

def H1 : Prop :=
  ∀ (A B W : Type) [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace W]
    [T2Space A] [CompactSpace A] [SimplyConnectedSpace A] [SecondCountableTopology A] [TopologicalSpace.MetrizableSpace A]
    [T2Space B] [CompactSpace B] [SimplyConnectedSpace B] [SecondCountableTopology B] [TopologicalSpace.MetrizableSpace B]
    [T2Space W] [CompactSpace W] [ChartedSpace (EuclideanHalfSpace 5) W] [SimplyConnectedSpace W]
    [SecondCountableTopology W] [TopologicalSpace.MetrizableSpace W]
    (i : A → W) (j : B → W), Nonempty (A ≃ₜ B) →
    IsClosedEmbedding i → IsClosedEmbedding j → Disjoint (range i) (range j) →
    range i ∪ range j = (𝓡∂ 5).boundary W →
    (∃ e : A ≃ₕ W, ⇑e.toFun = i) → (∃ e : B ≃ₕ W, ⇑e.toFun = j) →
    (¬ ∃ Ψ : W ≃ₜ A × I, Ψ '' range i = univ ×ˢ {1} ∧ Ψ '' range j = univ ×ˢ {0}) →
    ∃ Ψ : W ≃ₜ A × I, Ψ '' range i = univ ×ˢ {0} ∧ Ψ '' range j = univ ×ˢ {1}

def H2 : Prop :=
  ∀ (A B W : Type) [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace W]
    [T2Space A] [CompactSpace A] [SimplyConnectedSpace A] [SecondCountableTopology A] [TopologicalSpace.MetrizableSpace A]
    [T2Space B] [CompactSpace B] [SimplyConnectedSpace B] [SecondCountableTopology B] [TopologicalSpace.MetrizableSpace B]
    [T2Space W] [CompactSpace W] [ChartedSpace (EuclideanHalfSpace 5) W] [SimplyConnectedSpace W]
    [SecondCountableTopology W] [TopologicalSpace.MetrizableSpace W]
    (i : A → W) (j : B → W), ¬ Nonempty (A ≃ₜ B) →
    IsClosedEmbedding i → IsClosedEmbedding j → Disjoint (range i) (range j) →
    range i ∪ range j = (𝓡∂ 5).boundary W →
    (∃ e : A ≃ₕ W, ⇑e.toFun = i) → (∃ e : B ≃ₕ W, ⇑e.toFun = j) →
    (¬ ∃ Ψ : W ≃ₜ A × I, Ψ '' range i = univ ×ˢ {1} ∧ Ψ '' range j = univ ×ˢ {0}) →
    ∃ Ψ : W ≃ₜ A × I, Ψ '' range i = univ ×ˢ {0} ∧ Ψ '' range j = univ ×ˢ {1}

theorem main : H1 → H2 →
    OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 A B W _ _ _ _ _ _ _ _ _ _ _ _ _ i j hscA hi hj hdisj hbdry heA heB
  let _ : SecondCountableTopology A := hscA
  let _ : SecondCountableTopology (EuclideanHalfSpace 5) :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  let _ : SecondCountableTopology W := secondCountable_of_compact_charted (H := EuclideanHalfSpace 5)
  let _ : SecondCountableTopology B := hj.isEmbedding.isInducing.secondCountableTopology
  let _ : TopologicalSpace.MetrizableSpace A := TopologicalSpace.metrizableSpace_of_t3_secondCountable A
  let _ : TopologicalSpace.MetrizableSpace B := TopologicalSpace.metrizableSpace_of_t3_secondCountable B
  let _ : TopologicalSpace.MetrizableSpace W := TopologicalSpace.metrizableSpace_of_t3_secondCountable W
  by_cases hrev : ∃ Ψ : W ≃ₜ A × I, Ψ '' range i = univ ×ˢ {1} ∧ Ψ '' range j = univ ×ˢ {0}
  · exact reverse_ends_product hrev
  · by_cases hAB : Nonempty (A ≃ₜ B)
    · exact h1 A B W i j hAB hi hj hdisj hbdry heA heB hrev
    · exact h2 A B W i j hAB hi hj hdisj hbdry heA heB hrev

end OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H1_R1_H2_R1_H2_R1_H1_R1
