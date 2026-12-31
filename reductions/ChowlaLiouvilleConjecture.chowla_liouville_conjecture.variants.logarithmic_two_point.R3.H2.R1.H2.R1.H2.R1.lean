import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_logarithmic_two_point_R3_H2_R1_H2_R1

/-!
Refine H2 at a = 1204.
-/

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_logarithmic_two_point_R3_H2_R1_H2_R1_H2_R1

open Filter Topology Finset ArithmeticFunction

def H1 : Prop :=
  ∀ a : ℕ, 602 < a → a ≤ 1204 → ∀ ε : ℝ, 0 < ε →
    ∃ (W₀ : ℕ) (H₀ : ℝ), 0 < H₀ ∧
      ∀ P₀ P₁ : ℕ, W₀ ≤ P₀ →
        H₀ ≤ (∑ p ∈ (Finset.Icc P₀ P₁).filter Nat.Prime, (1 / (p : ℝ))) →
        ∀ᶠ N : ℕ in atTop,
          (∑ p ∈ (Finset.Icc P₀ P₁).filter Nat.Prime,
            (1 / (p : ℝ)) *
              |∑ n ∈ Finset.Icc 1 N,
                (ArithmeticFunction.liouville n * ArithmeticFunction.liouville (n + p * a) : ℝ)|) ≤
            ε * (∑ p ∈ (Finset.Icc P₀ P₁).filter Nat.Prime, (1 / (p : ℝ))) * (N : ℝ)

def H2 : Prop :=
  ∀ a : ℕ, 1204 < a → ∀ ε : ℝ, 0 < ε →
    ∃ (W₀ : ℕ) (H₀ : ℝ), 0 < H₀ ∧
      ∀ P₀ P₁ : ℕ, W₀ ≤ P₀ →
        H₀ ≤ (∑ p ∈ (Finset.Icc P₀ P₁).filter Nat.Prime, (1 / (p : ℝ))) →
        ∀ᶠ N : ℕ in atTop,
          (∑ p ∈ (Finset.Icc P₀ P₁).filter Nat.Prime,
            (1 / (p : ℝ)) *
              |∑ n ∈ Finset.Icc 1 N,
                (ArithmeticFunction.liouville n * ArithmeticFunction.liouville (n + p * a) : ℝ)|) ≤
            ε * (∑ p ∈ (Finset.Icc P₀ P₁).filter Nat.Prime, (1 / (p : ℝ))) * (N : ℝ)

theorem main : H1 → H2 → OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_logarithmic_two_point_R3_H2_R1_H2_R1.H2 := by
  intro h1 h2 a hlo
  by_cases h : a ≤ 1204
  · exact h1 a hlo h
  · exact h2 a (Nat.lt_of_not_ge h)

end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_logarithmic_two_point_R3_H2_R1_H2_R1_H2_R1
