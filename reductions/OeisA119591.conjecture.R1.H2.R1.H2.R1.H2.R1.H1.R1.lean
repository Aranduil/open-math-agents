import OMAReductions.R_OeisA119591_conjecture_R1_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (303, 606] at b = 454.
-/

namespace OMA.R_OeisA119591_conjecture_R1_H2_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ b : ℕ, 303 < b → b ≤ 454 → (∀ c d : ℕ, 2 ≤ d → b ≠ c ^ d) →
    ∀ a : ℕ, 1 ≤ a → 19 < b ^ a → ∃ m > 0, a ∣ m ∧ (2 * b ^ m - 1).Prime

def H2 : Prop :=
  ∀ b : ℕ, 454 < b → b ≤ 606 → (∀ c d : ℕ, 2 ≤ d → b ≠ c ^ d) →
    ∀ a : ℕ, 1 ≤ a → 19 < b ^ a → ∃ m > 0, a ∣ m ∧ (2 * b ^ m - 1).Prime

theorem main : H1 → H2 → OMA.R_OeisA119591_conjecture_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 b hlo hhi
  by_cases h : b ≤ 454
  · exact h1 b hlo h
  · exact h2 b (Nat.lt_of_not_ge h) hhi

end OMA.R_OeisA119591_conjecture_R1_H2_R1_H2_R1_H2_R1_H1_R1
