import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R2_H3_R1_H2_R2_H2_R2_H2_R1_H2_R1

/-!
Refine H2 at k = 1268.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R2_H3_R1_H2_R2_H2_R2_H2_R1_H2_R1_H2_R1

open Finset
open scoped BigOperators

def H1 : Prop :=
  ∀ k : ℕ, 634 < k → k ≤ 1268 → ∃ n : ℕ, k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ k → ∑ i ∈ Finset.range (k + 1), (n - i).factorization p ≤
      ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) ∧
    (∀ p : ℕ, p.Prime → k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i → (n - i).factorization p ≤
      ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card)

def H2 : Prop :=
  ∀ k : ℕ, 1268 < k → ∃ n : ℕ, k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ k → ∑ i ∈ Finset.range (k + 1), (n - i).factorization p ≤
      ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) ∧
    (∀ p : ℕ, p.Prime → k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i → (n - i).factorization p ≤
      ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R2_H3_R1_H2_R2_H2_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 1268
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R2_H3_R1_H2_R2_H2_R2_H2_R1_H2_R1_H2_R1
