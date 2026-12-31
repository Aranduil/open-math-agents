import OMAReductions.R_Erdos28_erdos_28_R1_H1_R3_H1_R1_H3_R1

-- Reduction Erdos28.erdos_28.R1.H1.R3.H1.R1.H3.R1.H3.R1 of step Erdos28.erdos_28.R1.H1.R3.H1.R1.H3.R1.H3
-- Credit: @adavidzh


namespace OMA.R_Erdos28_erdos_28_R1_H1_R3_H1_R1_H3_R1_H3_R1

open Finset AdditiveCombinatorics
open OMA.R_Erdos28_erdos_28_R1_H1_R3_H1_R1_H3_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (A : Finset ℕ), A.Nonempty → A ⊆ Iic 325 → A.card ∈ Icc 41 53 →
    18 ≤ (A.filter (· ≤ 164)).card →
    (∀ n ≤ 650, sumRep (A : Set ℕ) n ≤ 7) →
    let D := (Iic 329).filter fun n => ¬ ∃ a ∈ A, ∃ b ∈ A, a + b = n
    D ⊆ Icc 326 329 →
    ∀ x ∈ Icc 326 329, ∀ y ∈ Icc 326 329, x ≠ y →
      (∀ n ∈ D, (∃ a ∈ A, x + a = n) ∨ (∃ b ∈ A, y + b = n)) →
      (∃ n ∈ D, ¬ ∃ a ∈ A, x + a = n) →
      (∃ n ∈ D, ¬ ∃ b ∈ A, y + b = n) →
      (∀ a ∈ A, sumRep (A : Set ℕ) (x + a) ≤ 5) →
      (∀ b ∈ A, sumRep (A : Set ℕ) (y + b) ≤ 5) →
      ∃ a ∈ A, ∃ b ∈ A, x + a = y + b ∧ 3 < sumRep (A : Set ℕ) (x + a)

/-- Second half. -/
def H2 : Prop :=
  ∀ (A : Finset ℕ), ¬ A.Nonempty → A ⊆ Iic 325 → A.card ∈ Icc 41 53 →
    18 ≤ (A.filter (· ≤ 164)).card →
    (∀ n ≤ 650, sumRep (A : Set ℕ) n ≤ 7) →
    let D := (Iic 329).filter fun n => ¬ ∃ a ∈ A, ∃ b ∈ A, a + b = n
    D ⊆ Icc 326 329 →
    ∀ x ∈ Icc 326 329, ∀ y ∈ Icc 326 329, x ≠ y →
      (∀ n ∈ D, (∃ a ∈ A, x + a = n) ∨ (∃ b ∈ A, y + b = n)) →
      (∃ n ∈ D, ¬ ∃ a ∈ A, x + a = n) →
      (∃ n ∈ D, ¬ ∃ b ∈ A, y + b = n) →
      (∀ a ∈ A, sumRep (A : Set ℕ) (x + a) ≤ 5) →
      (∀ b ∈ A, sumRep (A : Set ℕ) (y + b) ≤ 5) →
      ∃ a ∈ A, ∃ b ∈ A, x + a = y + b ∧ 3 < sumRep (A : Set ℕ) (x + a)

theorem main : H1 → H2 →
    OMA.R_Erdos28_erdos_28_R1_H1_R3_H1_R1_H3_R1.H3 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro A
  by_cases hc : A.Nonempty
  · exact @h1 A hc
  · exact @h2 A hc

end OMA.R_Erdos28_erdos_28_R1_H1_R3_H1_R1_H3_R1_H3_R1
