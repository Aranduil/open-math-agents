import OMAReductions.R_Erdos28_erdos_28_R3_H2_R2

-- Reduction Erdos28.erdos_28.R3.H2.R2.H2.R1 of step Erdos28.erdos_28.R3.H2.R2.H2
-- Credit: @adavidzh

open Filter Set AdditiveCombinatorics Finset
open scoped BigOperators Classical Pointwise

namespace OMA.R_Erdos28_erdos_28_R3_H2_R2_H2_R1

open OMA.R_Erdos28_erdos_28_R3_H2_R2

/-- First half. -/
def H1 : Prop :=
  ∀ (B : Set ℕ) (C : ℕ), B.Nonempty → (0 : ℕ) ∈ B →
    (∀ n : ℕ, 1 ≤ sumRep B n ∧ sumRep B n ≤ C) →
    (∀ a ∈ B, Odd (sumRep B (2 * a))) →
    (∀ N : ℕ, let S := (Finset.Iic N).filter (· ∈ B)
      N + 1 ≤ S.card ^ 2 ∧
      S.card ^ 2 ≤ C * (2 * N + 1) ∧
      S.card ^ 4 ≤ (2 * N + 1) * ∑ n ∈ Finset.range (2 * N + 1), sumRep (S : Set ℕ) n ^ 2 ∧
      ∑ n ∈ Finset.range (2 * N + 1), sumRep (S : Set ℕ) n ^ 2 ≤ C * S.card ^ 2) →
    (∀ r : ℝ, 0 < r → r < 1 →
      let f : ℝ := ∑' a : ℕ, if a ∈ B then r ^ a else 0
      f ^ 2 = ∑' n : ℕ, (sumRep B n : ℝ) * r ^ n ∧
      1 ≤ (1 - r) * f ^ 2 ∧
      (1 - r) * f ^ 2 ≤ (C : ℝ) ∧
      (1 - r) * f ^ 2 ≤ (1 - r) * ∑' n : ℕ, (sumRep B n : ℝ) ^ 2 * r ^ n ∧
      (1 - r) * ∑' n : ℕ, (sumRep B n : ℝ) ^ 2 * r ^ n ≤ (C : ℝ) * ((1 - r) * f ^ 2)) →
    (∃ r₀ : ℝ, r₀ < 1 ∧
      ∀ r : ℝ, max 0 r₀ < r → r < 1 →
        2 < (1 - r) * (∑' a : ℕ, if a ∈ B then r ^ a else 0) ^ 2) →
    False

-- ============================================================================
-- Section 5: Main assembly
-- ============================================================================

/-- Second half. -/
def H2 : Prop :=
  ∀ (B : Set ℕ) (C : ℕ), ¬ B.Nonempty → (0 : ℕ) ∈ B →
    (∀ n : ℕ, 1 ≤ sumRep B n ∧ sumRep B n ≤ C) →
    (∀ a ∈ B, Odd (sumRep B (2 * a))) →
    (∀ N : ℕ, let S := (Finset.Iic N).filter (· ∈ B)
      N + 1 ≤ S.card ^ 2 ∧
      S.card ^ 2 ≤ C * (2 * N + 1) ∧
      S.card ^ 4 ≤ (2 * N + 1) * ∑ n ∈ Finset.range (2 * N + 1), sumRep (S : Set ℕ) n ^ 2 ∧
      ∑ n ∈ Finset.range (2 * N + 1), sumRep (S : Set ℕ) n ^ 2 ≤ C * S.card ^ 2) →
    (∀ r : ℝ, 0 < r → r < 1 →
      let f : ℝ := ∑' a : ℕ, if a ∈ B then r ^ a else 0
      f ^ 2 = ∑' n : ℕ, (sumRep B n : ℝ) * r ^ n ∧
      1 ≤ (1 - r) * f ^ 2 ∧
      (1 - r) * f ^ 2 ≤ (C : ℝ) ∧
      (1 - r) * f ^ 2 ≤ (1 - r) * ∑' n : ℕ, (sumRep B n : ℝ) ^ 2 * r ^ n ∧
      (1 - r) * ∑' n : ℕ, (sumRep B n : ℝ) ^ 2 * r ^ n ≤ (C : ℝ) * ((1 - r) * f ^ 2)) →
    (∃ r₀ : ℝ, r₀ < 1 ∧
      ∀ r : ℝ, max 0 r₀ < r → r < 1 →
        2 < (1 - r) * (∑' a : ℕ, if a ∈ B then r ^ a else 0) ^ 2) →
    False

-- ============================================================================
-- Section 5: Main assembly
-- ============================================================================

theorem main : H1 → H2 →
    OMA.R_Erdos28_erdos_28_R3_H2_R2.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro B C
  by_cases hc : B.Nonempty
  · exact @h1 B C hc
  · exact @h2 B C hc

end OMA.R_Erdos28_erdos_28_R3_H2_R2_H2_R1
