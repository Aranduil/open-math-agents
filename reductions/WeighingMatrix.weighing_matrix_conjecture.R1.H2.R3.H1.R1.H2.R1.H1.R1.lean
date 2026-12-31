import OMAReductions.R_WeighingMatrix_weighing_matrix_conjecture_R1_H2_R3_H1_R1_H2_R1

/-!
Bisect H1 band (1, 11] at q = 6.
-/

namespace OMA.R_WeighingMatrix_weighing_matrix_conjecture_R1_H2_R3_H1_R1_H2_R1_H1_R1

open Matrix WeighingMatrix Finset

def H1 : Prop :=
  ∀ q : ℕ, 1 < q → q ≤ 6 → Odd q → ¬ IsPrimePow (4*q-1) → ¬ IsPrimePow (8*q-1) →
    ∃ A : Fin (8*q-1) → Fin (8*q-1) → ℤ,
      (∀ i j, A i j = 0 ∨ A i j = 1) ∧
      (∀ i j, A i j + A j i = if i = j then 0 else 1) ∧
      ∀ i j, i ≠ j → (∑ x, A i x * A j x) ≤ 2 * (q : ℤ) - 1

def H2 : Prop :=
  ∀ q : ℕ, 6 < q → q ≤ 11 → Odd q → ¬ IsPrimePow (4*q-1) → ¬ IsPrimePow (8*q-1) →
    ∃ A : Fin (8*q-1) → Fin (8*q-1) → ℤ,
      (∀ i j, A i j = 0 ∨ A i j = 1) ∧
      (∀ i j, A i j + A j i = if i = j then 0 else 1) ∧
      ∀ i j, i ≠ j → (∑ x, A i x * A j x) ≤ 2 * (q : ℤ) - 1

theorem main : H1 → H2 → OMA.R_WeighingMatrix_weighing_matrix_conjecture_R1_H2_R3_H1_R1_H2_R1.H1 := by
  intro h1 h2 q hlo hhi
  by_cases h : q ≤ 6
  · exact h1 q hlo h
  · exact h2 q (Nat.lt_of_not_ge h) hhi

end OMA.R_WeighingMatrix_weighing_matrix_conjecture_R1_H2_R3_H1_R1_H2_R1_H1_R1
