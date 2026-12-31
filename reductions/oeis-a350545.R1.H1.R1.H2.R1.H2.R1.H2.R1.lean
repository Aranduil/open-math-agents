import OMAReductions.R_oeis_a350545_R1_H1_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 1224.
-/

namespace OMA.R_oeis_a350545_R1_H1_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a350545

def H1 : Prop :=
  ∀ n : ℕ, 612 < n → n ≤ 1224 → n ≠ 9 →
    ∀ k : ℕ, 2 ∣ k → ¬ Squarefree k → ¬ IsSquare k →
      period k = Nat.nth Nat.Prime (n-1) →
      k < (3^(Nat.nth Nat.Prime (n-1) - 1) + 2)^2 →
      ∃ j < k, ¬ IsSquare j ∧ period j = period k

def H2 : Prop :=
  ∀ n : ℕ, 1224 < n → n ≠ 9 →
    ∀ k : ℕ, 2 ∣ k → ¬ Squarefree k → ¬ IsSquare k →
      period k = Nat.nth Nat.Prime (n-1) →
      k < (3^(Nat.nth Nat.Prime (n-1) - 1) + 2)^2 →
      ∃ j < k, ¬ IsSquare j ∧ period j = period k

theorem main : H1 → H2 → OMA.R_oeis_a350545_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1224
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a350545_R1_H1_R1_H2_R1_H2_R1_H2_R1
