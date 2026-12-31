import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3_H2_R2_H2_R2_H2_R1_H1_R1_H1_R1

/-!
Refine H2 at k = 300.
-/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3_H2_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1

open scoped BigOperators

def H1 : Prop :=
  ∀ k L N : ℕ, 150 < k → k ≤ 300 → k ≤ 300 → ∃ n : ℕ, N ≤ n ∧ k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ k + 1 → p ^ (k + 1) ∣ n + 1) ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → ∀ i ≤ k,
      p ∣ n - i → p ^ L ≤ n - i)

def H2 : Prop :=
  ∀ k L N : ℕ, 300 < k → k ≤ 300 → ∃ n : ℕ, N ≤ n ∧ k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ k + 1 → p ^ (k + 1) ∣ n + 1) ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → ∀ i ≤ k,
      p ∣ n - i → p ^ L ≤ n - i)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3_H2_R2_H2_R2_H2_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 k L N hlo
  by_cases h : k ≤ 300
  · exact h1 k L N hlo h
  · exact h2 k L N (Nat.lt_of_not_ge h)

end OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3_H2_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1
