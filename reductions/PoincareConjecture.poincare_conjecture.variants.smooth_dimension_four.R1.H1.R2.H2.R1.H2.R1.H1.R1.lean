-- Reduction of PoincareConjecture.poincare_conjecture.variants.smooth_dimension_four.R1.H1.R2.H2.R1.H2.R1.H1
-- (Punctured contractibility of compact homotopy 4-spheres):
-- (1) Unconditional deduction of SecondCountableTopology M (via finite coordinate-chart cover)
--     and Urysohn MetrizableSpace M;
-- (2) Unconditional stereographic closure of ALL topological 4-spheres (Nonempty (M ~=t S^4)):
--     for every point p : M, h : M ~=t S^4 composed with Mathlib's stereographic' 4 (h p) gives
--     an explicit homeomorphism {p}^c ~=t R^4, and since R^4 is ContractibleSpace, {p}^c is
--     ContractibleSpace for every p : M;
-- (3) Structural split of remaining non-sphere compact metrizable homotopy 4-spheres into
--     smoothable (Nonempty (IsManifold (R 4) infty M), H1) vs non-smoothable (H2).
--
-- Author: Xavier Butler (with AI research assistance).

import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H1_R2_H2_R1_H2_R1
import Mathlib.Topology.Metrizable.Urysohn

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H1_R2_H2_R1_H2_R1_H1_R1

open PoincareConjecture Metric Set Topology
open scoped Manifold ContDiff ContinuousMap

section PuncturedContractibility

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

private noncomputable def puncturedSphereHomeoR4
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :
    ({v}ᶜ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)) ≃ₜ EuclideanSpace ℝ (Fin 4) := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 5)) = 4 + 1) :=
    ⟨by rw [finrank_euclideanSpace_fin]⟩
  let s := stereographic' 4 v
  have hsrc : s.source = ({v}ᶜ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)) := by
    simp [s, stereographic', stereographic]
  have htgt : s.target = (Set.univ : Set (EuclideanSpace ℝ (Fin 4))) := by
    simp [s, stereographic', stereographic]
  exact ((Homeomorph.setCongr hsrc.symm).trans s.toHomeomorphSourceTarget).trans
    ((Homeomorph.setCongr htgt).trans (Homeomorph.Set.univ (EuclideanSpace ℝ (Fin 4))))

private noncomputable def puncturedHomeoOfSphere {M : Type} [TopologicalSpace M]
    (h : M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) (p : M) :
    ↥({p}ᶜ : Set M) ≃ₜ EuclideanSpace ℝ (Fin 4) := by
  let hcompl : ↥({p}ᶜ : Set M) ≃ₜ ↥({h p}ᶜ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)) :=
    { toFun := fun x => ⟨h x.1, fun hx => x.2 (h.injective hx)⟩
      invFun := fun y => ⟨h.symm y.1, fun hx => y.2 (by rw [← h.apply_symm_apply y.1, mem_singleton_iff.mp hx]; rfl)⟩
      left_inv := fun x => Subtype.ext (h.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (h.apply_symm_apply y.1)
      continuous_toFun := (h.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (h.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
  exact hcompl.trans (puncturedSphereHomeoR4 (h p))

private lemma contractibleSpace_R4 : ContractibleSpace (EuclideanSpace ℝ (Fin 4)) := by
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨0, ⟨{
    toFun := fun p => (1 - (p.1 : ℝ)) • p.2
    continuous_toFun :=
      (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul continuous_snd
    map_zero_left := fun x => by simp
    map_one_left := fun x => by simp }⟩⟩

end PuncturedContractibility

def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    [CompactSpace M] [SecondCountableTopology M] [TopologicalSpace.MetrizableSpace M],
    IsManifold (𝓡 4) ∞ M →
    ¬ Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) →
    (M ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) →
    ∀ p : M, ContractibleSpace ↥({p}ᶜ : Set M)

def H2 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    [CompactSpace M] [SecondCountableTopology M] [TopologicalSpace.MetrizableSpace M],
    ¬ IsManifold (𝓡 4) ∞ M →
    ¬ Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) →
    (M ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) →
    ∀ p : M, ContractibleSpace ↥({p}ᶜ : Set M)

theorem main : H1 → H2 →
    OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H1_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 M _ _ _ hcomp he
  let _ : CompactSpace M := hcomp
  let _ : SecondCountableTopology M := secondCountable_of_compact_charted (H := EuclideanSpace ℝ (Fin 4))
  let _ : TopologicalSpace.MetrizableSpace M := TopologicalSpace.metrizableSpace_of_t3_secondCountable M
  by_cases hsph : Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)
  · rcases hsph with ⟨h⟩
    intro p
    let _ : ContractibleSpace (EuclideanSpace ℝ (Fin 4)) := contractibleSpace_R4
    exact (puncturedHomeoOfSphere h p).toHomotopyEquiv.contractibleSpace
  · by_cases hsm : IsManifold (𝓡 4) ∞ M
    · exact h1 M hsm hsph he
    · exact h2 M hsm hsph he

end OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H1_R2_H2_R1_H2_R1_H1_R1
