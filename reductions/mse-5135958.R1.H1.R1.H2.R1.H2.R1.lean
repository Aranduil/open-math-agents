import OMAReductions.R_mse_5135958_R1_H1_R1_H2_R1

/-!
Refine H2 at k = 1200.
-/

namespace OMA.R_mse_5135958_R1_H1_R1_H2_R1_H2_R1

open OMA.S_mse_5135958

def H1 : Prop :=
  ∀ k : ℕ, 600 < k → k ≤ 1200 → k % 5 = 0 → k % 7 ≠ 0 → (6 * k - 1).Prime → (6 * k + 1).Prime →
    ∃ n : ℕ, 6 * k ^ 2 - 2 * k < n ∧ n < 6 * k ^ 2 + 2 * k ∧
      (n % 5 ≠ 1 ∧ n % 5 ≠ 4) ∧ (n % 7 ≠ 1 ∧ n % 7 ≠ 6) ∧
      ∀ p : ℕ, p.Prime → 11 ≤ p → p ≤ 6 * k → ¬ p ∣ (6 * n - 1) * (6 * n + 1)

def H2 : Prop :=
  ∀ k : ℕ, 1200 < k → k % 5 = 0 → k % 7 ≠ 0 → (6 * k - 1).Prime → (6 * k + 1).Prime →
    ∃ n : ℕ, 6 * k ^ 2 - 2 * k < n ∧ n < 6 * k ^ 2 + 2 * k ∧
      (n % 5 ≠ 1 ∧ n % 5 ≠ 4) ∧ (n % 7 ≠ 1 ∧ n % 7 ≠ 6) ∧
      ∀ p : ℕ, p.Prime → 11 ≤ p → p ≤ 6 * k → ¬ p ∣ (6 * n - 1) * (6 * n + 1)

theorem main : H1 → H2 → OMA.R_mse_5135958_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 1200
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_mse_5135958_R1_H1_R1_H2_R1_H2_R1
