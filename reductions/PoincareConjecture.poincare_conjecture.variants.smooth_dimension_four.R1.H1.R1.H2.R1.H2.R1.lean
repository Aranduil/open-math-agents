import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H1_R1_H2_R1

/-!
Split H2 by SecondCountableTopology A vs ¬ SecondCountableTopology A.
-/

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H1_R1_H2_R1_H2_R1

open PoincareConjecture Metric Set Topology
open scoped Manifold ContinuousMap unitInterval Topology

def H1 : Prop :=
  ∀ (A B W : Type) [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace W]
    [T2Space A] [CompactSpace A] [SimplyConnectedSpace A]
    [T2Space B] [CompactSpace B] [SimplyConnectedSpace B]
    [T2Space W] [CompactSpace W] [ChartedSpace (EuclideanHalfSpace 5) W] [SimplyConnectedSpace W]
    (i : A → W) (j : B → W), SecondCountableTopology A → IsClosedEmbedding i → IsClosedEmbedding j → Disjoint (range i) (range j) →
    range i ∪ range j = (𝓡∂ 5).boundary W →
    (∃ e : A ≃ₕ W, ⇑e.toFun = i) → (∃ e : B ≃ₕ W, ⇑e.toFun = j) →
    ∃ Ψ : W ≃ₜ A × I, Ψ '' range i = univ ×ˢ {0} ∧ Ψ '' range j = univ ×ˢ {1}

def H2 : Prop :=
  ∀ (A B W : Type) [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace W]
    [T2Space A] [CompactSpace A] [SimplyConnectedSpace A]
    [T2Space B] [CompactSpace B] [SimplyConnectedSpace B]
    [T2Space W] [CompactSpace W] [ChartedSpace (EuclideanHalfSpace 5) W] [SimplyConnectedSpace W]
    (i : A → W) (j : B → W), ¬ SecondCountableTopology A → IsClosedEmbedding i → IsClosedEmbedding j → Disjoint (range i) (range j) →
    range i ∪ range j = (𝓡∂ 5).boundary W →
    (∃ e : A ≃ₕ W, ⇑e.toFun = i) → (∃ e : B ≃ₕ W, ⇑e.toFun = j) →
    ∃ Ψ : W ≃ₜ A × I, Ψ '' range i = univ ×ˢ {0} ∧ Ψ '' range j = univ ×ˢ {1}

theorem main : H1 → H2 → OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 A B W _ _ _ _ _ _ _ _ _ _ _ _ _ i j
  by_cases h : SecondCountableTopology A
  · exact h1 A B W i j h
  · exact h2 A B W i j (h)

end OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H1_R1_H2_R1_H2_R1
