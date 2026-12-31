import OMAReductions.R_OeisA38771_conjecture1_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-!
Bisect H1 band (300, 600] at k = 450.
-/

namespace OMA.R_OeisA38771_conjecture1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1

open Filter Finset

def H1 : Prop :=
  ∀ k N : ℕ, 300 < k → k ≤ 450 → 1 ≤ k → ∃ n : ℕ, N ≤ n ∧ ∃ q r : ℕ,
    (q.Prime ∧ r.Prime ∧ Nat.nth Nat.Prime n ≤ q ∧ Nat.nth Nat.Prime n ≤ r ∧
        ((∏ i ∈ range n, Nat.nth Nat.Prime i) + q * r).Prime) ∧
      k * (q * r) ≤ (k + 1) * Nat.nth Nat.Prime n ^ 2

def H2 : Prop :=
  ∀ k N : ℕ, 450 < k → k ≤ 600 → 1 ≤ k → ∃ n : ℕ, N ≤ n ∧ ∃ q r : ℕ,
    (q.Prime ∧ r.Prime ∧ Nat.nth Nat.Prime n ≤ q ∧ Nat.nth Nat.Prime n ≤ r ∧
        ((∏ i ∈ range n, Nat.nth Nat.Prime i) + q * r).Prime) ∧
      k * (q * r) ≤ (k + 1) * Nat.nth Nat.Prime n ^ 2

theorem main : H1 → H2 → OMA.R_OeisA38771_conjecture1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 k N hlo hhi
  by_cases h : k ≤ 450
  · exact h1 k N hlo h
  · exact h2 k N (Nat.lt_of_not_ge h) hhi

end OMA.R_OeisA38771_conjecture1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
