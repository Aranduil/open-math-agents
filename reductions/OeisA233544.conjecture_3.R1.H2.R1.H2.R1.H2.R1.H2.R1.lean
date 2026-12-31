import OMAReductions.R_OeisA233544_conjecture_3_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 2804.
-/

namespace OMA.R_OeisA233544_conjecture_3_R1_H2_R1_H2_R1_H2_R1_H2_R1

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ n : ℕ, 1402 < n → n ≤ 2804 → Odd n →
    ∃ k r : ℕ, 0 < r ∧ (k = r ^ 2 ∨ k = 2 * r ^ 2) ∧ k + 2 < n ∧
      (2 < σ 1 k + (n - k).totient ^ 2 →
        Odd (σ 1 k + (n - k).totient ^ 2) →
        Nat.Prime (σ 1 k + (n - k).totient ^ 2))

def H2 : Prop :=
  ∀ n : ℕ, 2804 < n → Odd n →
    ∃ k r : ℕ, 0 < r ∧ (k = r ^ 2 ∨ k = 2 * r ^ 2) ∧ k + 2 < n ∧
      (2 < σ 1 k + (n - k).totient ^ 2 →
        Odd (σ 1 k + (n - k).totient ^ 2) →
        Nat.Prime (σ 1 k + (n - k).totient ^ 2))

theorem main : H1 → H2 → OMA.R_OeisA233544_conjecture_3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 2804
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_OeisA233544_conjecture_3_R1_H2_R1_H2_R1_H2_R1_H2_R1
