import OMAReductions.R_EulerBrick_four_dim_euler_brick_existence_R1_H1_R1_H2_R1

/-!
Bisect H1 band (303, 606] at n = 454.
-/

namespace OMA.R_EulerBrick_four_dim_euler_brick_existence_R1_H1_R1_H2_R1_H1_R1

open EulerBrick

def H1 : Prop :=
  ∀ n : ℕ, 303 < n → n ≤ 454 → ∃ sides : Fin n → ℕ+, IsEulerHyperBrick n sides

def H2 : Prop :=
  ∀ n : ℕ, 454 < n → n ≤ 606 → ∃ sides : Fin n → ℕ+, IsEulerHyperBrick n sides

theorem main : H1 → H2 → OMA.R_EulerBrick_four_dim_euler_brick_existence_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 454
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_EulerBrick_four_dim_euler_brick_existence_R1_H1_R1_H2_R1_H1_R1
