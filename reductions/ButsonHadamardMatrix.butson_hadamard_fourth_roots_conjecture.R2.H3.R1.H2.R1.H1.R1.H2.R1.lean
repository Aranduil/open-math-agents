import OMAReductions.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R2_H3_R1_H2_R1_H1_R1

-- Reduction ButsonHadamardMatrix.butson_hadamard_fourth_roots_conjecture.R2.H3.R1.H2.R1.H1.R1.H2.R1 of step ButsonHadamardMatrix.butson_hadamard_fourth_roots_conjecture.R2.H3.R1.H2.R1.H1.R1.H2
-- Credit: @adavidzh


namespace OMA.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R2_H3_R1_H2_R1_H1_R1_H2_R1

open scoped BigOperators

/-- First half. -/
def H1 : Prop :=
  ∀ (l : ℕ), l % 2 = 0 → 150 < l → l ≤ 300 → Even l → 123 ≤ l →
    (¬ ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ 2 * (l + 1) = p ^ k + 1) →
    l ∉ ({42, 46, 52, 58, 64, 66, 72, 80} : Finset ℕ) →
    ∃ a b : Fin l → ℂ,
      (∀ j, a j ^ 4 = 1 ∧ b j ^ 4 = 1) ∧
      (∑ j, a j) = 0 ∧
      (∑ j, b j) = 1 + Complex.I ∧
      (∀ i k : Fin l, i ≠ k →
        (∑ j : Fin l, (a (j + i) * star (a (j + k)) +
          b (j + i) * star (b (j + k)))) = -2)

/-- Second half. -/
def H2 : Prop :=
  ∀ (l : ℕ), l % 2 ≠ 0 → 150 < l → l ≤ 300 → Even l → 123 ≤ l →
    (¬ ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ 2 * (l + 1) = p ^ k + 1) →
    l ∉ ({42, 46, 52, 58, 64, 66, 72, 80} : Finset ℕ) →
    ∃ a b : Fin l → ℂ,
      (∀ j, a j ^ 4 = 1 ∧ b j ^ 4 = 1) ∧
      (∑ j, a j) = 0 ∧
      (∑ j, b j) = 1 + Complex.I ∧
      (∀ i k : Fin l, i ≠ k →
        (∑ j : Fin l, (a (j + i) * star (a (j + k)) +
          b (j + i) * star (b (j + k)))) = -2)

theorem main : H1 → H2 →
    OMA.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R2_H3_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro l
  by_cases hc : l % 2 = 0
  · exact @h1 l hc
  · exact @h2 l hc

end OMA.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R2_H3_R1_H2_R1_H1_R1_H2_R1
