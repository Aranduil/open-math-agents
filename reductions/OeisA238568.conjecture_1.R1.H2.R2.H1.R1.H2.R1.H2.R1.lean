import OMAReductions.R_OeisA238568_conjecture_1_R1_H2_R2_H1_R1_H2_R1

/-!
Refine H2 at n = 720.
-/

namespace OMA.R_OeisA238568_conjecture_1_R1_H2_R2_H1_R1_H2_R1_H2_R1

open Finset ArithmeticFunction

def H1 : Prop :=
  ∀ n : ℕ, 360 < n → n ≤ 720 → let f := fun k : ℕ => n^2 - Nat.primeCounting (k*n)
    (∑ k ∈ Ico 1 n, if 1 < k ∧ f (k-1) = f k then vonMangoldt (f k) else 0) ≤ (n : ℝ) / 12

def H2 : Prop :=
  ∀ n : ℕ, 720 < n → let f := fun k : ℕ => n^2 - Nat.primeCounting (k*n)
    (∑ k ∈ Ico 1 n, if 1 < k ∧ f (k-1) = f k then vonMangoldt (f k) else 0) ≤ (n : ℝ) / 12

theorem main : H1 → H2 → OMA.R_OeisA238568_conjecture_1_R1_H2_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 720
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_OeisA238568_conjecture_1_R1_H2_R2_H1_R1_H2_R1_H2_R1
