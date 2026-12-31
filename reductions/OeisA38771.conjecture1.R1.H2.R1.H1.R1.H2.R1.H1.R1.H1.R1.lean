import OMAReductions.R_OeisA38771_conjecture1_R1_H2_R1_H1_R1_H2_R1_H1_R1

/-!
Bisect H1 at k = 75.
-/

namespace OMA.R_OeisA38771_conjecture1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1

open Filter Finset

def H1 : Prop :=
  ∀ k N : ℕ, k ≤ 75 → 1 ≤ k → ∃ n : ℕ, N ≤ n ∧ ∃ q r : ℕ,
    (q.Prime ∧ r.Prime ∧ Nat.nth Nat.Prime n ≤ q ∧ Nat.nth Nat.Prime n ≤ r ∧
        ((∏ i ∈ range n, Nat.nth Nat.Prime i) + q * r).Prime) ∧
      k * (q * r) ≤ (k + 1) * Nat.nth Nat.Prime n ^ 2

def H2 : Prop :=
  ∀ k N : ℕ, 75 < k → k ≤ 150 → 1 ≤ k → ∃ n : ℕ, N ≤ n ∧ ∃ q r : ℕ,
    (q.Prime ∧ r.Prime ∧ Nat.nth Nat.Prime n ≤ q ∧ Nat.nth Nat.Prime n ≤ r ∧
        ((∏ i ∈ range n, Nat.nth Nat.Prime i) + q * r).Prime) ∧
      k * (q * r) ≤ (k + 1) * Nat.nth Nat.Prime n ^ 2

theorem main : H1 → H2 → OMA.R_OeisA38771_conjecture1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 k N hhi
  by_cases h : k ≤ 75
  · exact h1 k N h
  · exact h2 k N (Nat.lt_of_not_ge h) hhi

end OMA.R_OeisA38771_conjecture1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
