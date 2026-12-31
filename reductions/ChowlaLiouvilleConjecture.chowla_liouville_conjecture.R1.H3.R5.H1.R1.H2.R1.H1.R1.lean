import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R5_H1_R1_H2_R1

/-!
Bisect H1 band [3, 303] at k = 153.
-/

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R5_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ 153 → Odd k → ∀ g : Fin k → ℕ, StrictMono g → (∀ i, 0 < g i) →
    ∀ ε : ℝ, 0 < ε → ∃ H : ℕ, 1 ≤ H ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (∑ n ∈ Finset.Icc 1 N,
        |(∑ h ∈ Finset.Icc 1 H,
          (ArithmeticFunction.liouville (n + h) : ℝ) *
            ∏ i : Fin k, (ArithmeticFunction.liouville (n + h + g i) : ℝ)) / (H : ℝ)|) /
        (N : ℝ) ≤ ε

def H2 : Prop :=
  ∀ k : ℕ, 153 < k → k ≤ 303 → Odd k → ∀ g : Fin k → ℕ, StrictMono g → (∀ i, 0 < g i) →
    ∀ ε : ℝ, 0 < ε → ∃ H : ℕ, 1 ≤ H ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (∑ n ∈ Finset.Icc 1 N,
        |(∑ h ∈ Finset.Icc 1 H,
          (ArithmeticFunction.liouville (n + h) : ℝ) *
            ∏ i : Fin k, (ArithmeticFunction.liouville (n + h + g i) : ℝ)) / (H : ℝ)|) /
        (N : ℝ) ≤ ε

theorem main : H1 → H2 → OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R5_H1_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 153
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R5_H1_R1_H2_R1_H1_R1
