import OMAReductions.R_Erdos396_erdos_396_R51_H2_R2_H4_R1_H2_R1

/-!
Bisect H1 band (302, 604] at k = 453.
-/

namespace OMA.R_Erdos396_erdos_396_R51_H2_R2_H4_R1_H2_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ k : ℕ, 302 < k → k ≤ 453 → ∃ n : ℕ, k < n ∧
    (∏ p ∈ (k + 1).factorial.primeFactors, p ^ ((k + 1).factorial.factorization p + 1)) ∣ n + 1 ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → p ≤ 2 * k →
      (n.descFactorial (k + 1)).factorization p ≤ n.centralBinom.factorization p) ∧
    (∀ p : ℕ, p.Prime → 2 * k < p → n + n < p ^ 2 →
      ¬ p ∣ n.descFactorial (k + 1)) ∧
    (∀ p : ℕ, p.Prime → 2 * k < p → p ^ 2 ≤ n + n →
      ∀ i ≤ k, (p ∣ n - i) → (n - i).factorization p ≤ (n - i).centralBinom.factorization p)

def H2 : Prop :=
  ∀ k : ℕ, 453 < k → k ≤ 604 → ∃ n : ℕ, k < n ∧
    (∏ p ∈ (k + 1).factorial.primeFactors, p ^ ((k + 1).factorial.factorization p + 1)) ∣ n + 1 ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → p ≤ 2 * k →
      (n.descFactorial (k + 1)).factorization p ≤ n.centralBinom.factorization p) ∧
    (∀ p : ℕ, p.Prime → 2 * k < p → n + n < p ^ 2 →
      ¬ p ∣ n.descFactorial (k + 1)) ∧
    (∀ p : ℕ, p.Prime → 2 * k < p → p ^ 2 ≤ n + n →
      ∀ i ≤ k, (p ∣ n - i) → (n - i).factorization p ≤ (n - i).centralBinom.factorization p)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R51_H2_R2_H4_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 453
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos396_erdos_396_R51_H2_R2_H4_R1_H2_R1_H1_R1
