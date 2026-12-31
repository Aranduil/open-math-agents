import OMAReductions.R_mse_2148523_R1_H2_R1_H1_R1_H2_R1

/-!
Refine H2 at n = 1200.
-/

namespace OMA.R_mse_2148523_R1_H2_R1_H1_R1_H2_R1_H2_R1

open scoped BigOperators

def H1 : Prop :=
  ∀ n a : ℕ, 600 < n → n ≤ 1200 → 7 ≤ n → n + 2 ≤ a → a * (a + 1) ≠ n.factorial

def H2 : Prop :=
  ∀ n a : ℕ, 1200 < n → 7 ≤ n → n + 2 ≤ a → a * (a + 1) ≠ n.factorial

theorem main : H1 → H2 → OMA.R_mse_2148523_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n a hlo
  by_cases h : n ≤ 1200
  · exact h1 n a hlo h
  · exact h2 n a (Nat.lt_of_not_ge h)

end OMA.R_mse_2148523_R1_H2_R1_H1_R1_H2_R1_H2_R1
