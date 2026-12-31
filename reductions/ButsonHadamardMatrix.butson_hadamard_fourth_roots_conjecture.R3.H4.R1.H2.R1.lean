import OMAReductions.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R3_H4_R1

-- Reduction ButsonHadamardMatrix.butson_hadamard_fourth_roots_conjecture.R3.H4.R1.H2.R1 of step ButsonHadamardMatrix.butson_hadamard_fourth_roots_conjecture.R3.H4.R1.H2
-- Credit: @adavidzh


namespace OMA.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R3_H4_R1_H2_R1

open ButsonHadamardMatrix
open scoped Kronecker
open ButsonHadamardMatrix

/-- First half. -/
def H1 : Prop :=
  ∀ (m : ℕ), m % 2 = 0 → 465 < m → Odd m →
    (¬ ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p ^ k + 1 = 2 * m) →
    (¬ ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p ^ k + 1 = 4 * m) →
    (∃ W : Fin 4 → Matrix (Fin m) (Fin m) ℤ,
      (∀ a i j, W a i j = 1 ∨ W a i j = -1) ∧
      (∀ a b i k, (∑ j, W a i j * W b k j) = ∑ j, W b i j * W a k j) ∧
      ∀ i k, (∑ j : Fin m, ((W 0 i j * W 0 k j + W 1 i j * W 1 k j) +
        (W 2 i j * W 2 k j + W 3 i j * W 3 k j))) =
          if i = k then 4 * (m : ℤ) else 0) ∨
    (∃ a b : Fin (m - 1) → ℂ,
      (∀ j, a j ^ 4 = 1 ∧ b j ^ 4 = 1) ∧
      (∑ j, a j) = 0 ∧ (∑ j, b j) = 1 + Complex.I ∧
      ∀ i k : Fin (m - 1), i ≠ k →
        (∑ j : Fin (m - 1), (a (j+i) * star (a (j+k)) +
         b (j+i) * star (b (j+k)))) = -2)

/-- Second half. -/
def H2 : Prop :=
  ∀ (m : ℕ), m % 2 ≠ 0 → 465 < m → Odd m →
    (¬ ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p ^ k + 1 = 2 * m) →
    (¬ ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ 0 < k ∧ p ^ k + 1 = 4 * m) →
    (∃ W : Fin 4 → Matrix (Fin m) (Fin m) ℤ,
      (∀ a i j, W a i j = 1 ∨ W a i j = -1) ∧
      (∀ a b i k, (∑ j, W a i j * W b k j) = ∑ j, W b i j * W a k j) ∧
      ∀ i k, (∑ j : Fin m, ((W 0 i j * W 0 k j + W 1 i j * W 1 k j) +
        (W 2 i j * W 2 k j + W 3 i j * W 3 k j))) =
          if i = k then 4 * (m : ℤ) else 0) ∨
    (∃ a b : Fin (m - 1) → ℂ,
      (∀ j, a j ^ 4 = 1 ∧ b j ^ 4 = 1) ∧
      (∑ j, a j) = 0 ∧ (∑ j, b j) = 1 + Complex.I ∧
      ∀ i k : Fin (m - 1), i ≠ k →
        (∑ j : Fin (m - 1), (a (j+i) * star (a (j+k)) +
         b (j+i) * star (b (j+k)))) = -2)

theorem main : H1 → H2 →
    OMA.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R3_H4_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro m
  by_cases hc : m % 2 = 0
  · exact @h1 m hc
  · exact @h2 m hc

end OMA.R_ButsonHadamardMatrix_butson_hadamard_fourth_roots_conjecture_R3_H4_R1_H2_R1
