import OMAReductions.R_Green16_zhao_question_R1_H2_R2_H3_R1

-- Reduction Green16.zhao_question.R1.H2.R2.H3.R1.H2.R1 of step Green16.zhao_question.R1.H2.R2.H3.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Green16_zhao_question_R1_H2_R2_H3_R1_H2_R1

open Filter

/-- First half. -/
def H1 : Prop :=
  ∀ (k : ℕ), k % 2 = 0 → 311 < k → ∀ᶠ m : ℕ in atTop,
    ∃ A : Finset (Fin 3 → ZMod (2 ^ m)),
      (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, ∀ X ∈ A, ∀ Y ∈ A, ∀ Z ∈ A,
        (∀ i, x i + 2 * y i + 3 * z i = X i + 2 * Y i + 3 * Z i) →
        (x = X ∧ y = Y ∧ z = Z) ∨ (x = y ∧ X = Y ∧ x = Z ∧ z = X)) ∧
      (2 ^ m) ^ (k - 2) ≤ A.card ^ (k + 1)

/-- Second half. -/
def H2 : Prop :=
  ∀ (k : ℕ), k % 2 ≠ 0 → 311 < k → ∀ᶠ m : ℕ in atTop,
    ∃ A : Finset (Fin 3 → ZMod (2 ^ m)),
      (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, ∀ X ∈ A, ∀ Y ∈ A, ∀ Z ∈ A,
        (∀ i, x i + 2 * y i + 3 * z i = X i + 2 * Y i + 3 * Z i) →
        (x = X ∧ y = Y ∧ z = Z) ∨ (x = y ∧ X = Y ∧ x = Z ∧ z = X)) ∧
      (2 ^ m) ^ (k - 2) ≤ A.card ^ (k + 1)

theorem main : H1 → H2 →
    OMA.R_Green16_zhao_question_R1_H2_R2_H3_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k
  by_cases hc : k % 2 = 0
  · exact @h1 k hc
  · exact @h2 k hc

end OMA.R_Green16_zhao_question_R1_H2_R2_H3_R1_H2_R1
