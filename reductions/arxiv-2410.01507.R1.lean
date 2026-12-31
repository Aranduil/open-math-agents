import OMAStatements.S_arxiv_2410_01507

-- Reduction arxiv-2410.01507.R1 of Two-sided infinite self-avoiding walk in high dimensions
-- Credit: @adavidzh

namespace OMA.R_arxiv_2410_01507_R1
open OMA.S_arxiv_2410_01507
open MeasureTheory
open scoped BigOperators

/-- First half. -/
def H1 : Prop :=
  ∀ (d : ℕ), d % 2 = 0 → 2 ≤ d → d ≤ 4 →
    ∃! P : Measure (ℕ → Point d), IsProbabilityMeasure P ∧ P (infiniteWalks d) = 1 ∧
      ∀ k (z : Fin (k + 1) → Point d), IsFiniteWalk z →
        (P (prefixEvent z)).toReal =
          (P (escapeEvent z)).toReal / (connectiveConstant d) ^ k

/-- Second half. -/
def H2 : Prop :=
  ∀ (d : ℕ), d % 2 ≠ 0 → 2 ≤ d → d ≤ 4 →
    ∃! P : Measure (ℕ → Point d), IsProbabilityMeasure P ∧ P (infiniteWalks d) = 1 ∧
      ∀ k (z : Fin (k + 1) → Point d), IsFiniteWalk z →
        (P (prefixEvent z)).toReal =
          (P (escapeEvent z)).toReal / (connectiveConstant d) ^ k

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_2410_01507.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro d
  by_cases hc : d % 2 = 0
  · exact @h1 d hc
  · exact @h2 d hc

end OMA.R_arxiv_2410_01507_R1
