import OMAReductions.R_OeisA119591_conjecture_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at b = 1212.
-/

namespace OMA.R_OeisA119591_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ b : ℕ, 606 < b → b ≤ 1212 → (∀ c d : ℕ, 2 ≤ d → b ≠ c ^ d) →
    ∀ a : ℕ, 1 ≤ a → 19 < b ^ a → ∃ m > 0, a ∣ m ∧ (2 * b ^ m - 1).Prime

def H2 : Prop :=
  ∀ b : ℕ, 1212 < b → (∀ c d : ℕ, 2 ≤ d → b ≠ c ^ d) →
    ∀ a : ℕ, 1 ≤ a → 19 < b ^ a → ∃ m > 0, a ∣ m ∧ (2 * b ^ m - 1).Prime

theorem main : H1 → H2 → OMA.R_OeisA119591_conjecture_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 b hlo
  by_cases h : b ≤ 1212
  · exact h1 b hlo h
  · exact h2 b (Nat.lt_of_not_ge h)

end OMA.R_OeisA119591_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1
