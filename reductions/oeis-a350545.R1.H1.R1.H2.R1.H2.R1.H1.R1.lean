import OMAReductions.R_oeis_a350545_R1_H1_R1_H2_R1_H2_R1

/-!
Bisect H1 band (306, 612] at n = 459.
-/

namespace OMA.R_oeis_a350545_R1_H1_R1_H2_R1_H2_R1_H1_R1

open OMA.S_oeis_a350545

def H1 : Prop :=
  ∀ n : ℕ, 306 < n → n ≤ 459 → n ≠ 9 →
    ∀ k : ℕ, 2 ∣ k → ¬ Squarefree k → ¬ IsSquare k →
      period k = Nat.nth Nat.Prime (n-1) →
      k < (3^(Nat.nth Nat.Prime (n-1) - 1) + 2)^2 →
      ∃ j < k, ¬ IsSquare j ∧ period j = period k

def H2 : Prop :=
  ∀ n : ℕ, 459 < n → n ≤ 612 → n ≠ 9 →
    ∀ k : ℕ, 2 ∣ k → ¬ Squarefree k → ¬ IsSquare k →
      period k = Nat.nth Nat.Prime (n-1) →
      k < (3^(Nat.nth Nat.Prime (n-1) - 1) + 2)^2 →
      ∃ j < k, ¬ IsSquare j ∧ period j = period k

theorem main : H1 → H2 → OMA.R_oeis_a350545_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 459
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a350545_R1_H1_R1_H2_R1_H2_R1_H1_R1
