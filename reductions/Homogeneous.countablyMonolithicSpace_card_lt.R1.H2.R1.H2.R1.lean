import OMAReductions.R_Homogeneous_countablyMonolithicSpace_card_lt_R1_H2_R1

-- Reduction Homogeneous.countablyMonolithicSpace_card_lt.R1.H2.R1.H2.R1 of step Homogeneous.countablyMonolithicSpace_card_lt.R1.H2.R1.H2
-- Credit: @adavidzh

open Set Filter Topology TopologicalSpace Cardinal
open scoped Cardinal Topology

namespace OMA.R_Homogeneous_countablyMonolithicSpace_card_lt_R1_H2_R1_H2_R1

variable {X : Type} [TopologicalSpace X]
open OMA.R_Homogeneous_countablyMonolithicSpace_card_lt_R1_H2_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (X : Type) (_ : TopologicalSpace X), Nonempty X → T2Space X → CompactSpace X →
    Homogeneous.HomogeneousSpace X → Homogeneous.CountablyMonolithicSpace X →
    ¬ SeparableSpace X → ¬ SequentialSpace X →
    (∃ D : Set X, #D ≤ 𝔠 ∧ Dense D) →
    ∃ E : Set X, #E ≤ 𝔠 ∧
      (interior {x : X | ∃ A : Set X, A.Countable ∧ A ⊆ E ∧ x ∈ closure A}).Nonempty

/-- Second half. -/
def H2 : Prop :=
  ∀ (X : Type) (_ : TopologicalSpace X), ¬ Nonempty X → T2Space X → CompactSpace X →
    Homogeneous.HomogeneousSpace X → Homogeneous.CountablyMonolithicSpace X →
    ¬ SeparableSpace X → ¬ SequentialSpace X →
    (∃ D : Set X, #D ≤ 𝔠 ∧ Dense D) →
    ∃ E : Set X, #E ≤ 𝔠 ∧
      (interior {x : X | ∃ A : Set X, A.Countable ∧ A ⊆ E ∧ x ∈ closure A}).Nonempty

theorem main : H1 → H2 →
    OMA.R_Homogeneous_countablyMonolithicSpace_card_lt_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro X _v1_0
  by_cases hc : Nonempty X
  · exact @h1 X _v1_0 hc
  · exact @h2 X _v1_0 hc

end OMA.R_Homogeneous_countablyMonolithicSpace_card_lt_R1_H2_R1_H2_R1
