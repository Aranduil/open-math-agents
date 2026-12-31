import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R4_H2_R1_H2_R1_H1_R1

/-!
Refine H2 at k = 300.
-/

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R4_H2_R1_H2_R1_H1_R1_H2_R1

open Filter
open scoped Topology

def H1 : Prop :=
  ∀ k : ℕ, 150 < k → k ≤ 300 → k ≤ 300 → Even k → ∀ g : Fin k → ℕ, StrictMono g → (∀ i, 0 < g i) →
    ∀ c p : ℕ, 1 ≤ c → p.Prime →
      Tendsto
        (fun N : ℕ =>
          (∑ n ∈ Finset.Icc 1 (p * N),
            (ArithmeticFunction.liouville n : ℝ) *
              ∏ i : Fin k, (ArithmeticFunction.liouville (n + c * g i) : ℝ)) / ((p * N : ℕ) : ℝ) -
          (∑ n ∈ Finset.Icc 1 N,
            (ArithmeticFunction.liouville n : ℝ) *
              ∏ i : Fin k, (ArithmeticFunction.liouville (n + c * g i) : ℝ)) / (N : ℝ))
        atTop (𝓝 0)

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → k ≤ 300 → Even k → ∀ g : Fin k → ℕ, StrictMono g → (∀ i, 0 < g i) →
    ∀ c p : ℕ, 1 ≤ c → p.Prime →
      Tendsto
        (fun N : ℕ =>
          (∑ n ∈ Finset.Icc 1 (p * N),
            (ArithmeticFunction.liouville n : ℝ) *
              ∏ i : Fin k, (ArithmeticFunction.liouville (n + c * g i) : ℝ)) / ((p * N : ℕ) : ℝ) -
          (∑ n ∈ Finset.Icc 1 N,
            (ArithmeticFunction.liouville n : ℝ) *
              ∏ i : Fin k, (ArithmeticFunction.liouville (n + c * g i) : ℝ)) / (N : ℝ))
        atTop (𝓝 0)

theorem main : H1 → H2 → OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R4_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 300
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R4_H2_R1_H2_R1_H1_R1_H2_R1
