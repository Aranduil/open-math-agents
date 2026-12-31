import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R2_H2_R1_H2_R1

/-!
Bisect H1 at k = 150.
-/

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R2_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 150 → Even k → ∀ g : Fin k → ℕ, StrictMono g → (∀ i : Fin k, 0 < g i) →
    ∀ p : ℕ, p.Prime →
      Filter.Tendsto
        (fun M : ℕ =>
          (∑ m ∈ Finset.Icc 1 M,
            (ArithmeticFunction.liouville m : ℝ) *
              ∏ i : Fin k, (ArithmeticFunction.liouville (m + g i) : ℝ)) / (M : ℝ) +
          (∑ r ∈ Finset.Ico 1 p, ∑ m ∈ Finset.range M,
            (ArithmeticFunction.liouville (p * m + r) : ℝ) *
              ∏ i : Fin k, (ArithmeticFunction.liouville (p * m + p * g i + r) : ℝ)) /
            (((p - 1 : ℕ) : ℝ) * (M : ℝ)))
        Filter.atTop (nhds 0)

def H2 : Prop :=
  ∀ k : ℕ, 150 < k → k ≤ 300 → Even k → ∀ g : Fin k → ℕ, StrictMono g → (∀ i : Fin k, 0 < g i) →
    ∀ p : ℕ, p.Prime →
      Filter.Tendsto
        (fun M : ℕ =>
          (∑ m ∈ Finset.Icc 1 M,
            (ArithmeticFunction.liouville m : ℝ) *
              ∏ i : Fin k, (ArithmeticFunction.liouville (m + g i) : ℝ)) / (M : ℝ) +
          (∑ r ∈ Finset.Ico 1 p, ∑ m ∈ Finset.range M,
            (ArithmeticFunction.liouville (p * m + r) : ℝ) *
              ∏ i : Fin k, (ArithmeticFunction.liouville (p * m + p * g i + r) : ℝ)) /
            (((p - 1 : ℕ) : ℝ) * (M : ℝ)))
        Filter.atTop (nhds 0)

theorem main : H1 → H2 → OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 k hhi
  by_cases h : k ≤ 150
  · exact h1 k h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R2_H2_R1_H2_R1_H1_R1
