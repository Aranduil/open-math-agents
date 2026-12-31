import OMAReductions.R_EulerBrick_four_dim_euler_brick_existence_R1_H1_R1_H2_R1

/-!
Refine H2 at n = 1212.
-/

namespace OMA.R_EulerBrick_four_dim_euler_brick_existence_R1_H1_R1_H2_R1_H2_R1

open EulerBrick

def H1 : Prop :=
  ∀ n : ℕ, 606 < n → n ≤ 1212 → ∃ sides : Fin n → ℕ+, IsEulerHyperBrick n sides

def H2 : Prop :=
  ∀ n : ℕ, 1212 < n → ∃ sides : Fin n → ℕ+, IsEulerHyperBrick n sides

theorem main : H1 → H2 → OMA.R_EulerBrick_four_dim_euler_brick_existence_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1212
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_EulerBrick_four_dim_euler_brick_existence_R1_H1_R1_H2_R1_H2_R1
