import OMAStatements.S_mo_458218

-- Reduction mo-458218.R1 of Bound the volume of a variety of general type by its topology
-- Credit: @adavidzh

namespace OMA.R_mo_458218_R1
open OMA.S_mo_458218
open Filter Topology
open scoped ContDiff

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ) (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] (A : ℕ → Atlas n X), n % 2 = 0 → (∀ i, ComplexAtlas (A i) ∧ AmpleCanonical (A i)) →
      (∀ i j, SameSmoothStructure (A i) (A j)) →
      ∃ C : ℝ, ∀ i, ∃ v : ℝ, CanonicalVolume (A i) v ∧ v ≤ C

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ) (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] (A : ℕ → Atlas n X), n % 2 ≠ 0 → (∀ i, ComplexAtlas (A i) ∧ AmpleCanonical (A i)) →
      (∀ i j, SameSmoothStructure (A i) (A j)) →
      ∃ C : ℝ, ∀ i, ∃ v : ℝ, CanonicalVolume (A i) v ∧ v ≤ C

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_458218.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n X _inst2 _inst3 _inst4 A
  by_cases hc : n % 2 = 0
  · exact @h1 n X _inst2 _inst3 _inst4 A hc
  · exact @h2 n X _inst2 _inst3 _inst4 A hc

end OMA.R_mo_458218_R1
