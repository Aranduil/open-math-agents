import OMAReductions.R_OeisA38771_conjecture1_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-!
Refine H2 at k = 1200.
-/

namespace OMA.R_OeisA38771_conjecture1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

open Filter Finset

def H1 : Prop :=
  ∀ k N : ℕ, 600 < k → k ≤ 1200 → 1 ≤ k → ∃ n : ℕ, N ≤ n ∧ ∃ q r : ℕ,
    (q.Prime ∧ r.Prime ∧ Nat.nth Nat.Prime n ≤ q ∧ Nat.nth Nat.Prime n ≤ r ∧
        ((∏ i ∈ range n, Nat.nth Nat.Prime i) + q * r).Prime) ∧
      k * (q * r) ≤ (k + 1) * Nat.nth Nat.Prime n ^ 2

def H2 : Prop :=
  ∀ k N : ℕ, 1200 < k → 1 ≤ k → ∃ n : ℕ, N ≤ n ∧ ∃ q r : ℕ,
    (q.Prime ∧ r.Prime ∧ Nat.nth Nat.Prime n ≤ q ∧ Nat.nth Nat.Prime n ≤ r ∧
        ((∏ i ∈ range n, Nat.nth Nat.Prime i) + q * r).Prime) ∧
      k * (q * r) ≤ (k + 1) * Nat.nth Nat.Prime n ^ 2

theorem main : H1 → H2 → OMA.R_OeisA38771_conjecture1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k N hlo
  by_cases h : k ≤ 1200
  · exact h1 k N hlo h
  · exact h2 k N (Nat.lt_of_not_ge h)

end OMA.R_OeisA38771_conjecture1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
