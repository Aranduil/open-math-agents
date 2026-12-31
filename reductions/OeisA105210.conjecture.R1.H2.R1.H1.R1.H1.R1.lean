import OMAReductions.R_OeisA105210_conjecture_R1_H2_R1_H1_R1

/-!
Bisect H1 at r = 75.
-/

namespace OMA.R_OeisA105210_conjecture_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ r : ℕ, r ≤ 75 → ∃ M : ℕ, ∀ S : ℕ,
    (∃ A₀ : Finset ℕ,
      (∀ a ∈ A₀, 1 ≤ a ∧ a ≤ S) ∧
      M ≤ A₀.card ∧
      (∀ j ∈ A₀, ∀ k ∈ A₀, j ≠ k → ∀ m ≤ S,
        ¬ (m ∈ OeisA105210.sequenceSet j ∧ m ∈ OeisA105210.sequenceSet k))) →
    ∀ B : ℕ, ∃ A : Finset ℕ,
      (∀ a ∈ A, 1 ≤ a ∧ a ≤ S) ∧
      r ≤ A.card ∧
      (∀ j ∈ A, ∀ k ∈ A, j ≠ k → ∀ m ≤ B,
        ¬ (m ∈ OeisA105210.sequenceSet j ∧ m ∈ OeisA105210.sequenceSet k))

def H2 : Prop :=
  ∀ r : ℕ, 75 < r → r ≤ 150 → ∃ M : ℕ, ∀ S : ℕ,
    (∃ A₀ : Finset ℕ,
      (∀ a ∈ A₀, 1 ≤ a ∧ a ≤ S) ∧
      M ≤ A₀.card ∧
      (∀ j ∈ A₀, ∀ k ∈ A₀, j ≠ k → ∀ m ≤ S,
        ¬ (m ∈ OeisA105210.sequenceSet j ∧ m ∈ OeisA105210.sequenceSet k))) →
    ∀ B : ℕ, ∃ A : Finset ℕ,
      (∀ a ∈ A, 1 ≤ a ∧ a ≤ S) ∧
      r ≤ A.card ∧
      (∀ j ∈ A, ∀ k ∈ A, j ≠ k → ∀ m ≤ B,
        ¬ (m ∈ OeisA105210.sequenceSet j ∧ m ∈ OeisA105210.sequenceSet k))

theorem main : H1 → H2 → OMA.R_OeisA105210_conjecture_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 r hhi
  by_cases h : r ≤ 75
  · exact h1 r h
  · exact h2 r (Nat.lt_of_not_ge h) hhi

end OMA.R_OeisA105210_conjecture_R1_H2_R1_H1_R1_H1_R1
