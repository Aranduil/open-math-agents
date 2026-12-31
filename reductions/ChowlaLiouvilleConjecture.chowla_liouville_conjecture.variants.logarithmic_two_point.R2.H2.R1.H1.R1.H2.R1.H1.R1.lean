import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_logarithmic_two_point_R2_H2_R1_H1_R1_H2_R1

/-!
Bisect H1 band (300, 600] at a = 450.
-/

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_logarithmic_two_point_R2_H2_R1_H1_R1_H2_R1_H1_R1

open ArithmeticFunction

def H1 : Prop :=
  ∀ a q : ℕ, 300 < a → a ≤ 450 → 0 < q → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 1000 →
    ∃ K : ℕ, 0 < K ∧
    ∀ᶠ N : ℕ in Filter.atTop, (∑ i ∈ Finset.range N,
      |(∑ j ∈ Finset.range K, (liouville (i + 1 + (a + j * q)) : ℝ)) / K|) ≤ ε * N

def H2 : Prop :=
  ∀ a q : ℕ, 450 < a → a ≤ 600 → 0 < q → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 1000 →
    ∃ K : ℕ, 0 < K ∧
    ∀ᶠ N : ℕ in Filter.atTop, (∑ i ∈ Finset.range N,
      |(∑ j ∈ Finset.range K, (liouville (i + 1 + (a + j * q)) : ℝ)) / K|) ≤ ε * N

theorem main : H1 → H2 → OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_logarithmic_two_point_R2_H2_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 a q hlo hhi
  by_cases h : a ≤ 450
  · exact h1 a q hlo h
  · exact h2 a q (Nat.lt_of_not_ge h) hhi

end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_logarithmic_two_point_R2_H2_R1_H1_R1_H2_R1_H1_R1
