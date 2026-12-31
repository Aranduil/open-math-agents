import OMAReductions.R_BingBorsuk_bing_borsuk_conjecture_R2_H2_R1

-- Reduction BingBorsuk.bing_borsuk_conjecture.R2.H2.R1.H1.R1 of step BingBorsuk.bing_borsuk_conjecture.R2.H2.R1.H1
-- Credit: @adavidzh


namespace OMA.R_BingBorsuk_bing_borsuk_conjecture_R2_H2_R1_H1_R1

open Set Topology TopologicalSpace

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → n ≤ 300 → ∀ (X : Type) [TopologicalSpace X] [MetrizableSpace X]
    [HomogeneousSpace X] [IsAbsoluteNeighborhoodRetract X] [Nonempty X],
    HasLebesgueCoveringDimensionEq X n →
    ∃ f : ℕ → (Fin n → ℝ) → X, (∀ i, Continuous (f i)) ∧
      (∀ i, Function.Injective (f i)) ∧ (interior (⋃ i, range (f i))).Nonempty

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → n ≤ 300 → ∀ (X : Type) [TopologicalSpace X] [MetrizableSpace X]
    [HomogeneousSpace X] [IsAbsoluteNeighborhoodRetract X] [Nonempty X],
    HasLebesgueCoveringDimensionEq X n →
    ∃ f : ℕ → (Fin n → ℝ) → X, (∀ i, Continuous (f i)) ∧
      (∀ i, Function.Injective (f i)) ∧ (interior (⋃ i, range (f i))).Nonempty

theorem main : H1 → H2 →
    OMA.R_BingBorsuk_bing_borsuk_conjecture_R2_H2_R1.H1 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_BingBorsuk_bing_borsuk_conjecture_R2_H2_R1_H1_R1
