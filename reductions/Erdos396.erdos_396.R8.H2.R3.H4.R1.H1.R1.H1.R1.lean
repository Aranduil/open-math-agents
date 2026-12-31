import OMAReductions.R_Erdos396_erdos_396_R8_H2_R3_H4_R1_H1_R1

/-!
Bisect H1 at k = 75.
-/

namespace OMA.R_Erdos396_erdos_396_R8_H2_R3_H4_R1_H1_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 75 → ∃ n : ℕ, k < n ∧ (2 * k).factorial ^ 2 ∣ n + 1 ∧
    (∀ p : ℕ, p.Prime → 2 * k < p → 2 * n < p ^ 2 → ¬ p ∣ Nat.descFactorial n (k + 1)) ∧
    (∀ p : ℕ, p.Prime → 2 * k < p → p ^ 2 ≤ 2 * n → ∀ i ≤ k, p ∣ n - i →
      (n - i).factorization p ≤
        ((Finset.range (Nat.log p n + 1)).filter (fun r => p ≤ 2 * ((n / p ^ r) % p))).card)

def H2 : Prop :=
  ∀ k : ℕ, 75 < k → k ≤ 150 → ∃ n : ℕ, k < n ∧ (2 * k).factorial ^ 2 ∣ n + 1 ∧
    (∀ p : ℕ, p.Prime → 2 * k < p → 2 * n < p ^ 2 → ¬ p ∣ Nat.descFactorial n (k + 1)) ∧
    (∀ p : ℕ, p.Prime → 2 * k < p → p ^ 2 ≤ 2 * n → ∀ i ≤ k, p ∣ n - i →
      (n - i).factorization p ≤
        ((Finset.range (Nat.log p n + 1)).filter (fun r => p ≤ 2 * ((n / p ^ r) % p))).card)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R8_H2_R3_H4_R1_H1_R1.H1 := by
  intro h1 h2 k hhi
  by_cases h : k ≤ 75
  · exact h1 k h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos396_erdos_396_R8_H2_R3_H4_R1_H1_R1_H1_R1
