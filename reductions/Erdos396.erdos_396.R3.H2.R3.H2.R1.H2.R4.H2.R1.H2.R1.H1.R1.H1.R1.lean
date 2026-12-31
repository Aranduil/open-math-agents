import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R4_H2_R1_H2_R1_H1_R1

/-!
Bisect H1 at k = 75.
-/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R4_H2_R1_H2_R1_H1_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 75 → ∃ n : ℕ, k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ k + 1 →
      ∑ i ∈ range (k + 1), (n - i).factorization p ≤ (Nat.centralBinom n).factorization p) ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → ∀ i ≤ k,
      (n - i).factorization p ≤ (Nat.centralBinom n).factorization p)

def H2 : Prop :=
  ∀ k : ℕ, 75 < k → k ≤ 150 → ∃ n : ℕ, k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ k + 1 →
      ∑ i ∈ range (k + 1), (n - i).factorization p ≤ (Nat.centralBinom n).factorization p) ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → ∀ i ≤ k,
      (n - i).factorization p ≤ (Nat.centralBinom n).factorization p)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R4_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 k hhi
  by_cases h : k ≤ 75
  · exact h1 k h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R4_H2_R1_H2_R1_H1_R1_H1_R1
