import OMAReductions.R_oeis_a201560_R1_H2_R1_H1_R1_H2_R1

/-!
Refine H2 at n = 1204.
-/

namespace OMA.R_oeis_a201560_R1_H2_R1_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a201560
open scoped BigOperators

def H1 : Prop :=
  ∀ n : ℕ, 602 < n → n ≤ 1204 → Squarefree n → a n = 0 →
    2 ∉ n.primeFactors →
    (∀ p ∈ n.primeFactors, p-1 ∣ n-1 ∧ n/p ≡ 1 [MOD p]) →
    (∑ p ∈ n.primeFactors, n/p) = n+1 →
    (∀ m : ℕ, (∀ p ∈ n.primeFactors, p % m = 1) →
      2 ≡ n.primeFactors.card [MOD (m*m)] ∧ m*m+2 ≤ n.primeFactors.card) → n.Prime

def H2 : Prop :=
  ∀ n : ℕ, 1204 < n → Squarefree n → a n = 0 →
    2 ∉ n.primeFactors →
    (∀ p ∈ n.primeFactors, p-1 ∣ n-1 ∧ n/p ≡ 1 [MOD p]) →
    (∑ p ∈ n.primeFactors, n/p) = n+1 →
    (∀ m : ℕ, (∀ p ∈ n.primeFactors, p % m = 1) →
      2 ≡ n.primeFactors.card [MOD (m*m)] ∧ m*m+2 ≤ n.primeFactors.card) → n.Prime

theorem main : H1 → H2 → OMA.R_oeis_a201560_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1204
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a201560_R1_H2_R1_H1_R1_H2_R1_H2_R1
