import OMAReductions.R_OeisA210186_conjecture_1_R2_H3_R1_H2_R1

/-!
Refine H2 at n = 1208.
-/

namespace OMA.R_OeisA210186_conjecture_1_R2_H3_R1_H2_R1_H2_R1

open Finset UniqueFactorizationMonoid OeisA210186

def H1 : Prop :=
  ∀ n : ℕ, 604 < n → n ≤ 1208 → Odd (a n) → ¬ Squarefree (a n) →
    (∀ p ∈ (a n).primeFactors, p < Nat.nth Nat.Prime (n - 1)) →
    (∀ k : ℕ, 1 ≤ k → k < n →
      (∀ p ∈ (a n).primeFactors, p < Nat.nth Nat.Prime k) →
      ¬ (a n / radical (a n) ∣ Nat.nth Nat.Prime k + 1)) → False

def H2 : Prop :=
  ∀ n : ℕ, 1208 < n → Odd (a n) → ¬ Squarefree (a n) →
    (∀ p ∈ (a n).primeFactors, p < Nat.nth Nat.Prime (n - 1)) →
    (∀ k : ℕ, 1 ≤ k → k < n →
      (∀ p ∈ (a n).primeFactors, p < Nat.nth Nat.Prime k) →
      ¬ (a n / radical (a n) ∣ Nat.nth Nat.Prime k + 1)) → False

theorem main : H1 → H2 → OMA.R_OeisA210186_conjecture_1_R2_H3_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1208
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_OeisA210186_conjecture_1_R2_H3_R1_H2_R1_H2_R1
