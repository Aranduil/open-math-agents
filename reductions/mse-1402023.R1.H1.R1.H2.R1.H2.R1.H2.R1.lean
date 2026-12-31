import OMAReductions.R_mse_1402023_R1_H1_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 1200.
-/

namespace OMA.R_mse_1402023_R1_H1_R1_H2_R1_H2_R1_H2_R1

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ n p : ℕ, 600 < n → n ≤ 1200 → 0 < n → p.Prime → p ≠ 2 → p ∣ n →
    σ 1 ((σ 1 n) ^ σ 0 n) = (2 ^ (σ 0 n + 1) - 1) * σ 1 (n ^ σ 0 n) →
    p ∣ σ 1 n

def H2 : Prop :=
  ∀ n p : ℕ, 1200 < n → 0 < n → p.Prime → p ≠ 2 → p ∣ n →
    σ 1 ((σ 1 n) ^ σ 0 n) = (2 ^ (σ 0 n + 1) - 1) * σ 1 (n ^ σ 0 n) →
    p ∣ σ 1 n

theorem main : H1 → H2 → OMA.R_mse_1402023_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n p hlo
  by_cases h : n ≤ 1200
  · exact h1 n p hlo h
  · exact h2 n p (Nat.lt_of_not_ge h)

end OMA.R_mse_1402023_R1_H1_R1_H2_R1_H2_R1_H2_R1
