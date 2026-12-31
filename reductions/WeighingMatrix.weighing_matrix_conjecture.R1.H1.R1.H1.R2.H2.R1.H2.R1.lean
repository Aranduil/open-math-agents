import OMAReductions.R_WeighingMatrix_weighing_matrix_conjecture_R1_H1_R1_H1_R2_H2_R1

/-!
Refine H2 at m = 34.
-/

namespace OMA.R_WeighingMatrix_weighing_matrix_conjecture_R1_H1_R1_H1_R2_H2_R1_H2_R1

open WeighingMatrix
open Matrix Finset

def H1 : Prop :=
  ∀ m : ℕ, 17 < m → m ≤ 34 → m % 2 = 1 →
    ∃ c : Fin (4 * m - 3) → Fin (4 * m - 2) → Bool,
      ∀ i j, i ≠ j →
        #{x | c i x ≠ c j x} = 2 * m - 1 ∨ #{x | c i x ≠ c j x} = 2 * m

def H2 : Prop :=
  ∀ m : ℕ, 34 < m → m % 2 = 1 →
    ∃ c : Fin (4 * m - 3) → Fin (4 * m - 2) → Bool,
      ∀ i j, i ≠ j →
        #{x | c i x ≠ c j x} = 2 * m - 1 ∨ #{x | c i x ≠ c j x} = 2 * m

theorem main : H1 → H2 → OMA.R_WeighingMatrix_weighing_matrix_conjecture_R1_H1_R1_H1_R2_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 34
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_WeighingMatrix_weighing_matrix_conjecture_R1_H1_R1_H1_R2_H2_R1_H2_R1
