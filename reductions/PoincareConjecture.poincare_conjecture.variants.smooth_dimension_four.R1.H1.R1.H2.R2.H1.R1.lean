-- Reduction of PoincareConjecture.poincare_conjecture.variants.smooth_dimension_four.R1.H1.R1.H2.R2.H1
-- (Existence of a topological submersion p : W -> I without critical points on a 5D h-cobordism):
-- (1) Unconditional deduction of T2Space, CompactSpace, SecondCountableTopology, and Urysohn
--     MetrizableSpace for W, A, and B from CompactSpace W, T2Space W, ChartedSpace (EuclideanHalfSpace 5) W,
--     and IsClosedEmbedding i/j;
-- (2) Unconditional end-reversal symmetry via unitInterval.symm (t |-> 1 - t): a topological submersion
--     mapping range i to {1} and range j to {0} composes with sigma to map range i to {0} and range j to {1};
-- (3) Clean structural split by whether the boundary ends A and B are homeomorphic (Nonempty (A ~=t B)
--     vs not Nonempty (A ~=t B)).
--
-- Author: Xavier Butler (with AI research assistance).

import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H1_R1_H2_R2
import Mathlib.Topology.Metrizable.Urysohn

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H1_R1_H2_R2_H1_R1

open Set Topology
open scoped Manifold ContinuousMap unitInterval

section SubmersionCobordism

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

private def setImageSymmHomeo (V : Set I) :
    V ≃ₜ (unitIntervalSymmHomeo '' V : Set I) where
  toFun y := ⟨unitIntervalSymmHomeo y.1, ⟨y.1, y.2, rfl⟩⟩
  invFun z := ⟨unitIntervalSymmHomeo z.1, by
    rcases z.2 with ⟨y, hy, hyz⟩
    have : unitIntervalSymmHomeo z.1 = y := by
      rw [← hyz]; exact unitInterval.symm_symm y
    rwa [this]⟩
  left_inv y := Subtype.ext (unitInterval.symm_symm y.1)
  right_inv z := Subtype.ext (unitInterval.symm_symm z.1)
  continuous_toFun := (unitIntervalSymmHomeo.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (unitIntervalSymmHomeo.continuous.comp continuous_subtype_val).subtype_mk _

private lemma reverse_submersion {W : Type} [TopologicalSpace W] {R0 R1 : Set W}
    (hrev : ∃ p : C(W, I), R0 = p ⁻¹' {1} ∧ R1 = p ⁻¹' {0} ∧
      ∀ w : W, ∃ (O : Set W) (V : Set I), IsOpen O ∧ w ∈ O ∧ IsOpen V ∧
        ∃ e : O ≃ₜ EuclideanSpace ℝ (Fin 4) × V, ∀ x, (e x).2.val = p x.val) :
    ∃ p : C(W, I), R0 = p ⁻¹' {0} ∧ R1 = p ⁻¹' {1} ∧
      ∀ w : W, ∃ (O : Set W) (V : Set I), IsOpen O ∧ w ∈ O ∧ IsOpen V ∧
        ∃ e : O ≃ₜ EuclideanSpace ℝ (Fin 4) × V, ∀ x, (e x).2.val = p x.val := by
  obtain ⟨p, h0, h1, hsub⟩ := hrev
  let p' : C(W, I) := ⟨fun w => unitInterval.symm (p w), unitIntervalSymmHomeo.continuous.comp p.continuous⟩
  refine ⟨p', ?_, ?_, ?_⟩
  · rw [h0]
    ext w
    simp only [mem_preimage, mem_singleton_iff]
    constructor
    · intro hw
      change unitInterval.symm (p w) = 0
      rw [hw, unitInterval.symm_one]
    · intro hw
      have hsym : unitInterval.symm (unitInterval.symm (p w)) = unitInterval.symm 0 :=
        congrArg unitInterval.symm hw
      rwa [unitInterval.symm_symm, unitInterval.symm_zero] at hsym
  · rw [h1]
    ext w
    simp only [mem_preimage, mem_singleton_iff]
    constructor
    · intro hw
      change unitInterval.symm (p w) = 1
      rw [hw, unitInterval.symm_zero]
    · intro hw
      have hsym : unitInterval.symm (unitInterval.symm (p w)) = unitInterval.symm 1 :=
        congrArg unitInterval.symm hw
      rwa [unitInterval.symm_symm, unitInterval.symm_one] at hsym
  · intro w
    obtain ⟨O, V, hO, hw, hV, e, he⟩ := hsub w
    let V' : Set I := unitIntervalSymmHomeo '' V
    have hV' : IsOpen V' := unitIntervalSymmHomeo.isOpenMap V hV
    let e' : O ≃ₜ EuclideanSpace ℝ (Fin 4) × V' :=
      e.trans (Homeomorph.prodCongr (Homeomorph.refl _) (setImageSymmHomeo V))
    refine ⟨O, V', hO, hw, hV', e', fun x => ?_⟩
    change unitInterval.symm (e x).2.val = unitInterval.symm (p x.val)
    rw [he x]

end SubmersionCobordism

def H1 : Prop :=
  ∀ (A B W : Type) [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace W]
    [T2Space A] [CompactSpace A] [SecondCountableTopology A] [TopologicalSpace.MetrizableSpace A]
    [T2Space B] [CompactSpace B] [SecondCountableTopology B] [TopologicalSpace.MetrizableSpace B]
    [T2Space W] [CompactSpace W] [ChartedSpace (EuclideanHalfSpace 5) W] [SimplyConnectedSpace W]
    [SecondCountableTopology W] [TopologicalSpace.MetrizableSpace W]
    (i : A → W) (j : B → W), Nonempty (A ≃ₜ B) →
    IsClosedEmbedding i → IsClosedEmbedding j → Disjoint (range i) (range j) →
    range i ∪ range j = (𝓡∂ 5).boundary W →
    (∃ e : A ≃ₕ W, ⇑e.toFun = i) → (∃ e : B ≃ₕ W, ⇑e.toFun = j) →
    (¬ ∃ p : C(W, I), range i = p ⁻¹' {1} ∧ range j = p ⁻¹' {0} ∧
      ∀ w : W, ∃ (O : Set W) (V : Set I), IsOpen O ∧ w ∈ O ∧ IsOpen V ∧
        ∃ e : O ≃ₜ EuclideanSpace ℝ (Fin 4) × V, ∀ x, (e x).2.val = p x.val) →
    ∃ p : C(W, I), range i = p ⁻¹' {0} ∧ range j = p ⁻¹' {1} ∧
      ∀ w : W, ∃ (O : Set W) (V : Set I), IsOpen O ∧ w ∈ O ∧ IsOpen V ∧
        ∃ e : O ≃ₜ EuclideanSpace ℝ (Fin 4) × V, ∀ x, (e x).2.val = p x.val

def H2 : Prop :=
  ∀ (A B W : Type) [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace W]
    [T2Space A] [CompactSpace A] [SecondCountableTopology A] [TopologicalSpace.MetrizableSpace A]
    [T2Space B] [CompactSpace B] [SecondCountableTopology B] [TopologicalSpace.MetrizableSpace B]
    [T2Space W] [CompactSpace W] [ChartedSpace (EuclideanHalfSpace 5) W] [SimplyConnectedSpace W]
    [SecondCountableTopology W] [TopologicalSpace.MetrizableSpace W]
    (i : A → W) (j : B → W), ¬ Nonempty (A ≃ₜ B) →
    IsClosedEmbedding i → IsClosedEmbedding j → Disjoint (range i) (range j) →
    range i ∪ range j = (𝓡∂ 5).boundary W →
    (∃ e : A ≃ₕ W, ⇑e.toFun = i) → (∃ e : B ≃ₕ W, ⇑e.toFun = j) →
    (¬ ∃ p : C(W, I), range i = p ⁻¹' {1} ∧ range j = p ⁻¹' {0} ∧
      ∀ w : W, ∃ (O : Set W) (V : Set I), IsOpen O ∧ w ∈ O ∧ IsOpen V ∧
        ∃ e : O ≃ₜ EuclideanSpace ℝ (Fin 4) × V, ∀ x, (e x).2.val = p x.val) →
    ∃ p : C(W, I), range i = p ⁻¹' {0} ∧ range j = p ⁻¹' {1} ∧
      ∀ w : W, ∃ (O : Set W) (V : Set I), IsOpen O ∧ w ∈ O ∧ IsOpen V ∧
        ∃ e : O ≃ₜ EuclideanSpace ℝ (Fin 4) × V, ∀ x, (e x).2.val = p x.val

theorem main : H1 → H2 →
    OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H1_R1_H2_R2.H1 := by
  intro h1 h2 A B W _ _ _ _ _ _ _ i j hi hj hdisj hbdry heA heB
  let _ : T2Space A := hi.isEmbedding.t2Space
  let _ : T2Space B := hj.isEmbedding.t2Space
  let _ : CompactSpace A := isCompact_univ_iff.mp (hi.isCompact_preimage isCompact_univ)
  let _ : CompactSpace B := isCompact_univ_iff.mp (hj.isCompact_preimage isCompact_univ)
  let _ : SecondCountableTopology (EuclideanHalfSpace 5) :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  let _ : SecondCountableTopology W := secondCountable_of_compact_charted (H := EuclideanHalfSpace 5)
  let _ : SecondCountableTopology A := hi.isEmbedding.isInducing.secondCountableTopology
  let _ : SecondCountableTopology B := hj.isEmbedding.isInducing.secondCountableTopology
  let _ : TopologicalSpace.MetrizableSpace A := TopologicalSpace.metrizableSpace_of_t3_secondCountable A
  let _ : TopologicalSpace.MetrizableSpace B := TopologicalSpace.metrizableSpace_of_t3_secondCountable B
  let _ : TopologicalSpace.MetrizableSpace W := TopologicalSpace.metrizableSpace_of_t3_secondCountable W
  by_cases hrev : ∃ p : C(W, I), range i = p ⁻¹' {1} ∧ range j = p ⁻¹' {0} ∧
      ∀ w : W, ∃ (O : Set W) (V : Set I), IsOpen O ∧ w ∈ O ∧ IsOpen V ∧
        ∃ e : O ≃ₜ EuclideanSpace ℝ (Fin 4) × V, ∀ x, (e x).2.val = p x.val
  · exact reverse_submersion hrev
  · by_cases hAB : Nonempty (A ≃ₜ B)
    · exact h1 A B W i j hAB hi hj hdisj hbdry heA heB hrev
    · exact h2 A B W i j hAB hi hj hdisj hbdry heA heB hrev

end OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H1_R1_H2_R2_H1_R1
