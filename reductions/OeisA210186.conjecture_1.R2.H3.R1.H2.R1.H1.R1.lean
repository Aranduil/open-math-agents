import OMAReductions.R_OeisA210186_conjecture_1_R2_H3_R1_H2_R1

/-!
Bisect H1 band (302, 604] at n = 453.
-/

namespace OMA.R_OeisA210186_conjecture_1_R2_H3_R1_H2_R1_H1_R1

open Finset UniqueFactorizationMonoid OeisA210186

def H1 : Prop :=
  ∀ n : ℕ, 302 < n → n ≤ 453 → Odd (a n) → ¬ Squarefree (a n) →
    (∀ p ∈ (a n).primeFactors, p < Nat.nth Nat.Prime (n - 1)) →
    (∀ k : ℕ, 1 ≤ k → k < n →
      (∀ p ∈ (a n).primeFactors, p < Nat.nth Nat.Prime k) →
      ¬ (a n / radical (a n) ∣ Nat.nth Nat.Prime k + 1)) → False

def H2 : Prop :=
  ∀ n : ℕ, 453 < n → n ≤ 604 → Odd (a n) → ¬ Squarefree (a n) →
    (∀ p ∈ (a n).primeFactors, p < Nat.nth Nat.Prime (n - 1)) →
    (∀ k : ℕ, 1 ≤ k → k < n →
      (∀ p ∈ (a n).primeFactors, p < Nat.nth Nat.Prime k) →
      ¬ (a n / radical (a n) ∣ Nat.nth Nat.Prime k + 1)) → False

theorem main : H1 → H2 → OMA.R_OeisA210186_conjecture_1_R2_H3_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 453
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_OeisA210186_conjecture_1_R2_H3_R1_H2_R1_H1_R1
