import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R4_H2_R2_H2_R1_H1_R1

/-!
Bisect H1 at k = 75.
-/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R4_H2_R2_H2_R1_H1_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 75 → ∃ n : ℕ, k < n ∧ (k + 1).factorial ∣ n + 1 ∧
    (∀ p : ℕ, p.Prime → p ≤ k + 1 → k + 1 < 2 * p → p ^ 2 ∣ n + 1 - p →
      (k + 1).factorial.factorization p + ((n + 1) / p - 1).factorization p ≤
        n.centralBinom.factorization p) ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → ∀ i ≤ k,
      padicValNat p (n - i) ≤ n.centralBinom.factorization p)

def H2 : Prop :=
  ∀ k : ℕ, 75 < k → k ≤ 150 → ∃ n : ℕ, k < n ∧ (k + 1).factorial ∣ n + 1 ∧
    (∀ p : ℕ, p.Prime → p ≤ k + 1 → k + 1 < 2 * p → p ^ 2 ∣ n + 1 - p →
      (k + 1).factorial.factorization p + ((n + 1) / p - 1).factorization p ≤
        n.centralBinom.factorization p) ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → ∀ i ≤ k,
      padicValNat p (n - i) ≤ n.centralBinom.factorization p)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R4_H2_R2_H2_R1_H1_R1.H1 := by
  intro h1 h2 k hhi
  by_cases h : k ≤ 75
  · exact h1 k h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R4_H2_R2_H2_R1_H1_R1_H1_R1
