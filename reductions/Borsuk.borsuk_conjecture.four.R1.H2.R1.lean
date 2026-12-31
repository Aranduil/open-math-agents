import OMAReductions.R_Borsuk_borsuk_conjecture_four_R1

-- Reduction Borsuk.borsuk_conjecture.four.R1.H2.R1 of step Borsuk.borsuk_conjecture.four.R1.H2
-- Credit: @adavidzh

open scoped BigOperators

namespace OMA.R_Borsuk_borsuk_conjecture_four_R1_H2_R1

open OMA.R_Borsuk_borsuk_conjecture_four_R1

/-- First half. -/
def H1 : Prop :=
  ∃ (c : ℝ), c ≤ 1 ∧ 0 ≤ c ∧ c < 1 ∧
    ∀ (s : Finset (EuclideanSpace ℝ (Fin 4))) (d : ℝ), 0 < d →
      (∀ x ∈ s, ∀ y ∈ s, dist x y ≤ d) →
      (∃ p : Fin 4 → EuclideanSpace ℝ (Fin 4), (∀ i, p i ∈ s) ∧
        ∀ i j, i ≠ j → 19 / 20 * d < dist (p i) (p j)) →
      (¬ ∃ b : AffineBasis (Fin 5) ℝ (EuclideanSpace ℝ (Fin 4)), (∀ i, b i ∈ s) ∧
        ∀ i j, i ≠ j → 999 / 1000 * d ^ 2 ≤ dist (b i) (b j) ^ 2) →
      ∃ f : EuclideanSpace ℝ (Fin 4) → Fin 5,
        ∀ x ∈ s, ∀ y ∈ s, f x = f y → dist x y ≤ c * d

/-- Second half. -/
def H2 : Prop :=
  ∃ (c : ℝ), ¬ c ≤ 1 ∧ 0 ≤ c ∧ c < 1 ∧
    ∀ (s : Finset (EuclideanSpace ℝ (Fin 4))) (d : ℝ), 0 < d →
      (∀ x ∈ s, ∀ y ∈ s, dist x y ≤ d) →
      (∃ p : Fin 4 → EuclideanSpace ℝ (Fin 4), (∀ i, p i ∈ s) ∧
        ∀ i j, i ≠ j → 19 / 20 * d < dist (p i) (p j)) →
      (¬ ∃ b : AffineBasis (Fin 5) ℝ (EuclideanSpace ℝ (Fin 4)), (∀ i, b i ∈ s) ∧
        ∀ i j, i ≠ j → 999 / 1000 * d ^ 2 ≤ dist (b i) (b j) ^ 2) →
      ∃ f : EuclideanSpace ℝ (Fin 4) → Fin 5,
        ∀ x ∈ s, ∀ y ∈ s, f x = f y → dist x y ≤ c * d

theorem main : H1 → H2 →
    OMA.R_Borsuk_borsuk_conjecture_four_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨c, _hc, hrest⟩
  exact ⟨c, hrest⟩

end OMA.R_Borsuk_borsuk_conjecture_four_R1_H2_R1
