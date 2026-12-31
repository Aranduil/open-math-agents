import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_logarithmic_two_point_R2_H2_R1_H1_R1_H1_R1

/-!
Bisect H1 at a = 75.
-/

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_logarithmic_two_point_R2_H2_R1_H1_R1_H1_R1_H1_R1

open ArithmeticFunction

def H1 : Prop :=
  ∀ a q : ℕ, a ≤ 75 → 0 < q → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 1000 →
    ∃ K : ℕ, 0 < K ∧
    ∀ᶠ N : ℕ in Filter.atTop, (∑ i ∈ Finset.range N,
      |(∑ j ∈ Finset.range K, (liouville (i + 1 + (a + j * q)) : ℝ)) / K|) ≤ ε * N

def H2 : Prop :=
  ∀ a q : ℕ, 75 < a → a ≤ 150 → 0 < q → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 1000 →
    ∃ K : ℕ, 0 < K ∧
    ∀ᶠ N : ℕ in Filter.atTop, (∑ i ∈ Finset.range N,
      |(∑ j ∈ Finset.range K, (liouville (i + 1 + (a + j * q)) : ℝ)) / K|) ≤ ε * N

theorem main : H1 → H2 → OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_logarithmic_two_point_R2_H2_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 a q hhi
  by_cases h : a ≤ 75
  · exact h1 a q h
  · exact h2 a q (Nat.lt_of_not_ge h) hhi

end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_logarithmic_two_point_R2_H2_R1_H1_R1_H1_R1_H1_R1
