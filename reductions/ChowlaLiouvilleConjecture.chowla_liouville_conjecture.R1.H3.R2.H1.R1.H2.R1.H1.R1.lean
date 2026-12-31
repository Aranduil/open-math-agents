import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R2_H1_R1_H2_R1

/-!
Bisect H1 at r = 150.
-/

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R2_H1_R1_H2_R1_H1_R1

open Filter Topology

def H1 : Prop :=
  ∀ r : ℕ, r ≤ 150 → ∀ (g : Fin (2 * r + 3) → ℕ), StrictMono g → (∀ i : Fin (2 * r + 3), 0 < g i) →
    ∀ m : ℕ, 1 ≤ m → ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
      (m : ℤ) * |∑ n ∈ Finset.Icc 1 (t ^ 2),
        ArithmeticFunction.liouville n *
          ∏ i : Fin (2 * r + 3), ArithmeticFunction.liouville (n + g i)| ≤
        ((t ^ 2 : ℕ) : ℤ)

def H2 : Prop :=
  ∀ r : ℕ, 150 < r → r ≤ 300 → ∀ (g : Fin (2 * r + 3) → ℕ), StrictMono g → (∀ i : Fin (2 * r + 3), 0 < g i) →
    ∀ m : ℕ, 1 ≤ m → ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
      (m : ℤ) * |∑ n ∈ Finset.Icc 1 (t ^ 2),
        ArithmeticFunction.liouville n *
          ∏ i : Fin (2 * r + 3), ArithmeticFunction.liouville (n + g i)| ≤
        ((t ^ 2 : ℕ) : ℤ)

theorem main : H1 → H2 → OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R2_H1_R1_H2_R1.H1 := by
  intro h1 h2 r hhi
  by_cases h : r ≤ 150
  · exact h1 r h
  · exact h2 r (Nat.lt_of_not_ge h) hhi

end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R2_H1_R1_H2_R1_H1_R1
