import OMAReductions.R_SnakeInBox_snake_small_dimensions_R2_H2_R1_H1_R1

/-!
Bisect H1 at k = 75.
-/

namespace OMA.R_SnakeInBox_snake_small_dimensions_R2_H2_R1_H1_R1_H1_R1

open SnakeInBox List

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 75 → k < 9 →
    LongestSnakeInTheBox k ≤ ([0, 1, 2, 4, 7, 13, 26, 50, 98] : List ℕ).getD k 0

def H2 : Prop :=
  ∀ k : ℕ, 75 < k → k ≤ 150 → k < 9 →
    LongestSnakeInTheBox k ≤ ([0, 1, 2, 4, 7, 13, 26, 50, 98] : List ℕ).getD k 0

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R2_H2_R1_H1_R1.H1 := by
  intro h1 h2 k hhi
  by_cases h : k ≤ 75
  · exact h1 k h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_SnakeInBox_snake_small_dimensions_R2_H2_R1_H1_R1_H1_R1
