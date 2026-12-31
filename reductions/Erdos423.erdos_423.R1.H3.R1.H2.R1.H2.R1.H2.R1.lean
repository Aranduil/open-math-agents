import OMAReductions.R_Erdos423_erdos_423_R1_H3_R1_H2_R1_H2_R1

-- Reduction Erdos423.erdos_423.R1.H3.R1.H2.R1.H2.R1.H2.R1 of step Erdos423.erdos_423.R1.H3.R1.H2.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos423_erdos_423_R1_H3_R1_H2_R1_H2_R1_H2_R1

open Erdos423 Finset

/-- First half. -/
def H1 : Prop :=
  ∀ (a : ℕ → ℕ), Function.Injective a → ¬ Function.Injective a → IsHofstadterSeq a →
  let missed (L X : ℕ) : Finset ℕ := by
    classical
    exact (Icc 1 X).filter fun x => ¬ ∃ i j : ℕ, 1 ≤ i ∧ i < j ∧
      j + 1 ≤ i + L ∧ x = ∑ t ∈ Icc i j, a t
  ∀ L : ℕ, 2 ≤ L →
    ∃ B N : ℕ, L < B ∧ ∀ X : ℕ, N ≤ X →
      2 * (missed B X).card ≤ (missed L X).card

/-- Second half. -/
def H2 : Prop :=
  ∀ (a : ℕ → ℕ), ¬ Function.Injective a → ¬ Function.Injective a → IsHofstadterSeq a →
  let missed (L X : ℕ) : Finset ℕ := by
    classical
    exact (Icc 1 X).filter fun x => ¬ ∃ i j : ℕ, 1 ≤ i ∧ i < j ∧
      j + 1 ≤ i + L ∧ x = ∑ t ∈ Icc i j, a t
  ∀ L : ℕ, 2 ≤ L →
    ∃ B N : ℕ, L < B ∧ ∀ X : ℕ, N ≤ X →
      2 * (missed B X).card ≤ (missed L X).card

theorem main : H1 → H2 →
    OMA.R_Erdos423_erdos_423_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro a
  by_cases hc : Function.Injective a
  · exact @h1 a hc
  · exact @h2 a hc

end OMA.R_Erdos423_erdos_423_R1_H3_R1_H2_R1_H2_R1_H2_R1
