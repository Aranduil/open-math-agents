import OMAReductions.R_OeisA38771_conjecture1_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at m = 1204.
-/

namespace OMA.R_OeisA38771_conjecture1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Filter Finset

def H1 : Prop :=
  ∀ m : ℕ, 602 < m → m ≤ 1204 → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∃ q r : ℕ,
    (q.Prime ∧ r.Prime ∧ Nat.nth Nat.Prime n ≤ q ∧ Nat.nth Nat.Prime n ≤ r ∧
        ((∏ i ∈ range n, Nat.nth Nat.Prime i) + q * r).Prime) ∧
      m * (q * r) ≤ (2 * m + 1) * (Nat.nth Nat.Prime n) ^ 2

def H2 : Prop :=
  ∀ m : ℕ, 1204 < m → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∃ q r : ℕ,
    (q.Prime ∧ r.Prime ∧ Nat.nth Nat.Prime n ≤ q ∧ Nat.nth Nat.Prime n ≤ r ∧
        ((∏ i ∈ range n, Nat.nth Nat.Prime i) + q * r).Prime) ∧
      m * (q * r) ≤ (2 * m + 1) * (Nat.nth Nat.Prime n) ^ 2

theorem main : H1 → H2 → OMA.R_OeisA38771_conjecture1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 1204
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_OeisA38771_conjecture1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
