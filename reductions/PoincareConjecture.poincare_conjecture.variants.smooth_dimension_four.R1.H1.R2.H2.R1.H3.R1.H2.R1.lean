-- Reduction of PoincareConjecture.poincare_conjecture.variants.smooth_dimension_four.R1.H1.R2.H2.R1.H3.R1.H2
-- (Freedman's Theorem 1.2: smooth noncompact contractible 4-manifold simply connected at infinity
--  is homeomorphic to R^4):
-- (1) Unconditional deduction of LocallyCompactSpace X (from ChartedSpace (R^4) X and T2Space X)
--     and Urysohn MetrizableSpace X (from LocallyCompactSpace + T2Space + SecondCountableTopology);
-- (2) Unconditional closure of all standard-diffeomorphic smooth R^4s (Nonempty (X ~=m R^4)):
--     any diffeomorphism e : X ~=m R^4 forgets directly to e.toHomeomorph : X ~=t R^4;
-- (3) Taubes-Gompf canonical dichotomy for remaining exotic smooth contractible 4-manifolds
--     simply connected at infinity:
--       H1 (small exotic R^4): has a smooth open embedding into standard R^4;
--       H2 (large exotic R^4): has no smooth open embedding into standard R^4.
--
-- Author: Xavier Butler (with AI research assistance).

import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H1_R2_H2_R1_H3_R1
import Mathlib.Topology.Metrizable.Urysohn

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H1_R2_H2_R1_H3_R1_H2_R1

open PoincareConjecture Metric Set Topology
open scoped Manifold ContDiff ContinuousMap

section LocallyCompactMetrization

private lemma locallyCompact_of_charted_R4 {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] : LocallyCompactSpace X := by
  refine ⟨fun x n hn => ?_⟩
  rcases mem_nhds_iff.mp hn with ⟨U, hUn, hUopen, hxU⟩
  let e := chartAt (EuclideanSpace ℝ (Fin 4)) x
  have hx_src : x ∈ e.source := mem_chart_source (EuclideanSpace ℝ (Fin 4)) x
  have hopen_V : IsOpen (U ∩ e.source) := hUopen.inter e.open_source
  have hx_V : x ∈ U ∩ e.source := ⟨hxU, hx_src⟩
  let W : Set (EuclideanSpace ℝ (Fin 4)) := e.target ∩ e.symm ⁻¹' (U ∩ e.source)
  have hW_open : IsOpen W := e.isOpen_inter_preimage_symm hopen_V
  have hex_W : e x ∈ W := ⟨e.map_source hx_src, by simpa [e.left_inv hx_src] using hx_V⟩
  obtain ⟨K, hK_nhds, hK_sub, hK_cp⟩ :=
    LocallyCompactSpace.local_compact_nhds (e x) W (hW_open.mem_nhds hex_W)
  refine ⟨e.symm '' K, ?_, ?_, ?_⟩
  · have hpre_nhds : e ⁻¹' K ∈ 𝓝 x := (e.continuousAt hx_src).preimage_mem_nhds hK_nhds
    have hmem : e.source ∩ e ⁻¹' K ∈ 𝓝 x := Filter.inter_mem (e.open_source.mem_nhds hx_src) hpre_nhds
    refine Filter.mem_of_superset hmem ?_
    intro y hy
    exact ⟨e y, hy.2, e.left_inv hy.1⟩
  · rintro _ ⟨z, hzK, rfl⟩
    exact hUn (hK_sub hzK).2.1
  · exact hK_cp.image_of_continuousOn (e.continuousOn_symm.mono (hK_sub.trans inter_subset_left))

end LocallyCompactMetrization

def H1 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [TopologicalSpace.MetrizableSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] [IsManifold (𝓡 4) ∞ X] [ContractibleSpace X],
    ¬ CompactSpace X →
    ¬ Nonempty (X ≃ₘ⟮𝓡 4, 𝓡 4⟯ EuclideanSpace ℝ (Fin 4)) →
    (∃ f : X → EuclideanSpace ℝ (Fin 4), IsOpenEmbedding f ∧ ContMDiff (𝓡 4) (𝓡 4) ∞ f) →
    (∀ K : Set X, IsCompact K → ∃ (L : Set X) (hLK : Lᶜ ⊆ Kᶜ), IsCompact L ∧
      ∀ (x : ↥Lᶜ) (γ : Path x x), (γ.map (continuous_inclusion hLK)).Homotopic (Path.refl _)) →
    Nonempty (X ≃ₜ EuclideanSpace ℝ (Fin 4))

def H2 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [TopologicalSpace.MetrizableSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] [IsManifold (𝓡 4) ∞ X] [ContractibleSpace X],
    ¬ CompactSpace X →
    ¬ Nonempty (X ≃ₘ⟮𝓡 4, 𝓡 4⟯ EuclideanSpace ℝ (Fin 4)) →
    (¬ ∃ f : X → EuclideanSpace ℝ (Fin 4), IsOpenEmbedding f ∧ ContMDiff (𝓡 4) (𝓡 4) ∞ f) →
    (∀ K : Set X, IsCompact K → ∃ (L : Set X) (hLK : Lᶜ ⊆ Kᶜ), IsCompact L ∧
      ∀ (x : ↥Lᶜ) (γ : Path x x), (γ.map (continuous_inclusion hLK)).Homotopic (Path.refl _)) →
    Nonempty (X ≃ₜ EuclideanSpace ℝ (Fin 4))

theorem main : H1 → H2 →
    OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H1_R2_H2_R1_H3_R1.H2 := by
  intro h1 h2 X _ _ _ _ _ _ hnc hsci
  let _ : LocallyCompactSpace X := locallyCompact_of_charted_R4
  let _ : TopologicalSpace.MetrizableSpace X := TopologicalSpace.metrizableSpace_of_t3_secondCountable X
  by_cases hdiff : Nonempty (X ≃ₘ⟮𝓡 4, 𝓡 4⟯ EuclideanSpace ℝ (Fin 4))
  · rcases hdiff with ⟨e⟩
    exact ⟨e.toHomeomorph⟩
  · by_cases hsmall : ∃ f : X → EuclideanSpace ℝ (Fin 4), IsOpenEmbedding f ∧ ContMDiff (𝓡 4) (𝓡 4) ∞ f
    · exact h1 X hnc hdiff hsmall hsci
    · exact h2 X hnc hdiff hsmall hsci

end OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H1_R2_H2_R1_H3_R1_H2_R1
