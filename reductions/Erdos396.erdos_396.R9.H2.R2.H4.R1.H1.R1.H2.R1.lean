import OMAReductions.R_Erdos396_erdos_396_R9_H2_R2_H4_R1_H1_R1

/-!
Refine H2 at k = 300.
-/

namespace OMA.R_Erdos396_erdos_396_R9_H2_R2_H4_R1_H1_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ k : ℕ, 150 < k → k ≤ 300 → k ≤ 300 → ∃ n : ℕ, k < n ∧
    (k + 1).factorial * (∏ q ∈ (Finset.range (2 * k + 1)).filter Nat.Prime, q) ∣ n + 1 ∧
    2 ^ (padicValNat 2 (k + 1).factorial + 1) ∣ n + 1 ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 → 2 * k < p → 2 * n < p ^ 2 → ∀ i ≤ k, ¬ p ∣ n - i) ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 → 2 * k < p → p ^ 2 ≤ 2 * n → ∀ i ≤ k, p ∣ n - i →
      (n - i).factorization p ≤
        (Nat.centralBinom ((n - i) / p ^ (n - i).factorization p)).factorization p)

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → k ≤ 300 → ∃ n : ℕ, k < n ∧
    (k + 1).factorial * (∏ q ∈ (Finset.range (2 * k + 1)).filter Nat.Prime, q) ∣ n + 1 ∧
    2 ^ (padicValNat 2 (k + 1).factorial + 1) ∣ n + 1 ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 → 2 * k < p → 2 * n < p ^ 2 → ∀ i ≤ k, ¬ p ∣ n - i) ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 → 2 * k < p → p ^ 2 ≤ 2 * n → ∀ i ≤ k, p ∣ n - i →
      (n - i).factorization p ≤
        (Nat.centralBinom ((n - i) / p ^ (n - i).factorization p)).factorization p)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R9_H2_R2_H4_R1_H1_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 300
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos396_erdos_396_R9_H2_R2_H4_R1_H1_R1_H2_R1
