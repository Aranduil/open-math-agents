import OMAReductions.R_oeis_a366021_R1_H2_R1_H3_R1_H2_R1

/-!
Refine H2 at p = 1240.
-/

namespace OMA.R_oeis_a366021_R1_H2_R1_H3_R1_H2_R1_H2_R1

open OMA.S_oeis_a366021

def H1 : Prop :=
  ∀ p : ℕ, 620 < p → p ≤ 1240 → Nat.Prime p → ∀ B : ℕ, ∃ n : ℕ, B < n ∧
    ((∃ i : ℕ, i < n ∧ a i = p) ∨
      (p ∉ pre n ∧ 1 < Nat.gcd p ((pre n).getLastD 0) ∧
        1 < Nat.gcd p ((pre n).getD ((pre n).length - p) 0) ∧
        ∀ q : ℕ, q < p → Nat.Prime q → q ∉ pre n →
          ¬ (1 < Nat.gcd q ((pre n).getLastD 0) ∧
            1 < Nat.gcd q ((pre n).getD ((pre n).length - q) 0))))

def H2 : Prop :=
  ∀ p : ℕ, 1240 < p → Nat.Prime p → ∀ B : ℕ, ∃ n : ℕ, B < n ∧
    ((∃ i : ℕ, i < n ∧ a i = p) ∨
      (p ∉ pre n ∧ 1 < Nat.gcd p ((pre n).getLastD 0) ∧
        1 < Nat.gcd p ((pre n).getD ((pre n).length - p) 0) ∧
        ∀ q : ℕ, q < p → Nat.Prime q → q ∉ pre n →
          ¬ (1 < Nat.gcd q ((pre n).getLastD 0) ∧
            1 < Nat.gcd q ((pre n).getD ((pre n).length - q) 0))))

theorem main : H1 → H2 → OMA.R_oeis_a366021_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 p hlo
  by_cases h : p ≤ 1240
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a366021_R1_H2_R1_H3_R1_H2_R1_H2_R1
