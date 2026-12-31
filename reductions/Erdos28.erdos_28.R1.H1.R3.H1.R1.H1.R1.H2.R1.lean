import OMAReductions.R_Erdos28_erdos_28_R1_H1_R3_H1_R1_H1_R1

-- Reduction Erdos28.erdos_28.R1.H1.R3.H1.R1.H1.R1.H2.R1 of step Erdos28.erdos_28.R1.H1.R3.H1.R1.H1.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos28_erdos_28_R1_H1_R3_H1_R1_H1_R1_H2_R1

open Finset AdditiveCombinatorics
open scoped Classical
open OMA.R_Erdos28_erdos_28_R1_H1_R3_H1_R1_H1_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (A : Finset ℕ), A.Nonempty → A ⊆ Iic 164 → 19 ≤ A.card →
    (∀ n ≤ 164, ∃ a ∈ A, ∃ b ∈ A, a + b = n) →
    (∀ n ≤ 328, sumRep (A : Set ℕ) n ≤ 7) →
    let D := (Icc 165 328).filter (fun n => ¬ ∃ a ∈ A, ∃ b ∈ A, a + b = n)
    ∀ B : Finset ℕ, B ⊆ Icc 165 328 → A.card + B.card ≤ 34 →
      (∀ n ∈ D, ∃ x ∈ B, ∃ a ∈ A, x + a = n) →
      (∀ x ∈ B, ∃ n ∈ D, (∃ a ∈ A, x + a = n) ∧
        ∀ y ∈ B, ∀ a ∈ A, y + a = n → y = x) →
      (∀ x ∈ B, ∀ a ∈ A, x + a ≠ 329) →
      (∀ n ≤ 656, sumRep (↑(A ∪ B) : Set ℕ) n ≤ 7) →
      ∃ a ∈ A ∪ B, 5 < sumRep (↑(A ∪ B) : Set ℕ) (329+a)

/-- Second half. -/
def H2 : Prop :=
  ∀ (A : Finset ℕ), ¬ A.Nonempty → A ⊆ Iic 164 → 19 ≤ A.card →
    (∀ n ≤ 164, ∃ a ∈ A, ∃ b ∈ A, a + b = n) →
    (∀ n ≤ 328, sumRep (A : Set ℕ) n ≤ 7) →
    let D := (Icc 165 328).filter (fun n => ¬ ∃ a ∈ A, ∃ b ∈ A, a + b = n)
    ∀ B : Finset ℕ, B ⊆ Icc 165 328 → A.card + B.card ≤ 34 →
      (∀ n ∈ D, ∃ x ∈ B, ∃ a ∈ A, x + a = n) →
      (∀ x ∈ B, ∃ n ∈ D, (∃ a ∈ A, x + a = n) ∧
        ∀ y ∈ B, ∀ a ∈ A, y + a = n → y = x) →
      (∀ x ∈ B, ∀ a ∈ A, x + a ≠ 329) →
      (∀ n ≤ 656, sumRep (↑(A ∪ B) : Set ℕ) n ≤ 7) →
      ∃ a ∈ A ∪ B, 5 < sumRep (↑(A ∪ B) : Set ℕ) (329+a)

theorem main : H1 → H2 →
    OMA.R_Erdos28_erdos_28_R1_H1_R3_H1_R1_H1_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro A
  by_cases hc : A.Nonempty
  · exact @h1 A hc
  · exact @h2 A hc

end OMA.R_Erdos28_erdos_28_R1_H1_R3_H1_R1_H1_R1_H2_R1
