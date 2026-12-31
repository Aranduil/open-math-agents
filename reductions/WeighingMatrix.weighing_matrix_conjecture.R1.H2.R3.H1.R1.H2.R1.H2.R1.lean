import OMAReductions.R_WeighingMatrix_weighing_matrix_conjecture_R1_H2_R3_H1_R1_H2_R1

/-!
Refine H2 at q = 22.
-/

namespace OMA.R_WeighingMatrix_weighing_matrix_conjecture_R1_H2_R3_H1_R1_H2_R1_H2_R1

open Matrix WeighingMatrix Finset

def H1 : Prop :=
  ∀ q : ℕ, 11 < q → q ≤ 22 → Odd q → ¬ IsPrimePow (4*q-1) → ¬ IsPrimePow (8*q-1) →
    ∃ A : Fin (8*q-1) → Fin (8*q-1) → ℤ,
      (∀ i j, A i j = 0 ∨ A i j = 1) ∧
      (∀ i j, A i j + A j i = if i = j then 0 else 1) ∧
      ∀ i j, i ≠ j → (∑ x, A i x * A j x) ≤ 2 * (q : ℤ) - 1

def H2 : Prop :=
  ∀ q : ℕ, 22 < q → Odd q → ¬ IsPrimePow (4*q-1) → ¬ IsPrimePow (8*q-1) →
    ∃ A : Fin (8*q-1) → Fin (8*q-1) → ℤ,
      (∀ i j, A i j = 0 ∨ A i j = 1) ∧
      (∀ i j, A i j + A j i = if i = j then 0 else 1) ∧
      ∀ i j, i ≠ j → (∑ x, A i x * A j x) ≤ 2 * (q : ℤ) - 1

theorem main : H1 → H2 → OMA.R_WeighingMatrix_weighing_matrix_conjecture_R1_H2_R3_H1_R1_H2_R1.H2 := by
  intro h1 h2 q hlo
  by_cases h : q ≤ 22
  · exact h1 q hlo h
  · exact h2 q (Nat.lt_of_not_ge h)

end OMA.R_WeighingMatrix_weighing_matrix_conjecture_R1_H2_R3_H1_R1_H2_R1_H2_R1
