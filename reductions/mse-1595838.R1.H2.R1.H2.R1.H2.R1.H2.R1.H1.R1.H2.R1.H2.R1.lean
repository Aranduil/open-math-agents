import OMAReductions.R_mse_1595838_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

/-!
Refine H2 at n = 1200.
-/

namespace OMA.R_mse_1595838_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

open Polynomial Finset
open Finset
open Real

def H1 : Prop :=
  ∀ n p : ℕ, 600 < n → n ≤ 1200 → 8 < n →
    ¬ (n + 1).Prime →
    (∀ r : ℕ, r.Prime → n + 1 ≠ 2 * r) →
    (p.Prime ∧ p ∣ Nat.fib (n + 1) ∧ ∀ d : ℕ, 0 < d → d < n + 1 → ¬ p ∣ Nat.fib d) →
    5 < p →
    ¬ p ∣ Nat.fib n →
    (p - 1) ∣ (Nat.fib n).totient →
    (p % 5 = 1 ∨ p % 5 = 4 → (n + 1) ∣ (p - 1) ∧ (n + 1) ∣ (Nat.fib n).totient) →
    (p % 5 = 2 ∨ p % 5 = 3 → (n + 1) ∣ (p + 1)) →
    n + 1 ≤ p + 1 →
    55 * (Nat.fib (n + 1)).totient < 34 * Nat.fib (n + 1) →
    2 ≤ (Nat.fib (n + 1)).primeFactors.card →
    (¬ 3 ∣ (n + 1) ∧ 15 ≤ n + 1 → 3 ≤ (Nat.fib (n + 1)).primeFactors.card) →
    (¬ 3 ∣ (n + 1) ∧ ¬ 4 ∣ (n + 1) → 4 ≤ (Nat.fib (n + 1)).primeFactors.card) →
    (Nat.fib n).totient ≠ (Nat.fib (n + 1)).totient

def H2 : Prop :=
  ∀ n p : ℕ, 1200 < n → 8 < n →
    ¬ (n + 1).Prime →
    (∀ r : ℕ, r.Prime → n + 1 ≠ 2 * r) →
    (p.Prime ∧ p ∣ Nat.fib (n + 1) ∧ ∀ d : ℕ, 0 < d → d < n + 1 → ¬ p ∣ Nat.fib d) →
    5 < p →
    ¬ p ∣ Nat.fib n →
    (p - 1) ∣ (Nat.fib n).totient →
    (p % 5 = 1 ∨ p % 5 = 4 → (n + 1) ∣ (p - 1) ∧ (n + 1) ∣ (Nat.fib n).totient) →
    (p % 5 = 2 ∨ p % 5 = 3 → (n + 1) ∣ (p + 1)) →
    n + 1 ≤ p + 1 →
    55 * (Nat.fib (n + 1)).totient < 34 * Nat.fib (n + 1) →
    2 ≤ (Nat.fib (n + 1)).primeFactors.card →
    (¬ 3 ∣ (n + 1) ∧ 15 ≤ n + 1 → 3 ≤ (Nat.fib (n + 1)).primeFactors.card) →
    (¬ 3 ∣ (n + 1) ∧ ¬ 4 ∣ (n + 1) → 4 ≤ (Nat.fib (n + 1)).primeFactors.card) →
    (Nat.fib n).totient ≠ (Nat.fib (n + 1)).totient

theorem main : H1 → H2 → OMA.R_mse_1595838_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n p hlo
  by_cases h : n ≤ 1200
  · exact h1 n p hlo h
  · exact h2 n p (Nat.lt_of_not_ge h)

end OMA.R_mse_1595838_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
