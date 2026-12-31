import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_logarithmic_two_point_R3_H2_R1_H2_R1

/-!
Bisect H1 band (301, 602] at a = 451.
-/

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_logarithmic_two_point_R3_H2_R1_H2_R1_H1_R1

open Filter Topology Finset ArithmeticFunction

def H1 : Prop :=
  ∀ a : ℕ, 301 < a → a ≤ 451 → ∀ ε : ℝ, 0 < ε →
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
  ∀ a : ℕ, 451 < a → a ≤ 602 → ∀ ε : ℝ, 0 < ε →
    ∃ (W₀ : ℕ) (H₀ : ℝ), 0 < H₀ ∧
      ∀ P₀ P₁ : ℕ, W₀ ≤ P₀ →
        H₀ ≤ (∑ p ∈ (Finset.Icc P₀ P₁).filter Nat.Prime, (1 / (p : ℝ))) →
        ∀ᶠ N : ℕ in atTop,
          (∑ p ∈ (Finset.Icc P₀ P₁).filter Nat.Prime,
            (1 / (p : ℝ)) *
              |∑ n ∈ Finset.Icc 1 N,
                (ArithmeticFunction.liouville n * ArithmeticFunction.liouville (n + p * a) : ℝ)|) ≤
            ε * (∑ p ∈ (Finset.Icc P₀ P₁).filter Nat.Prime, (1 / (p : ℝ))) * (N : ℝ)

theorem main : H1 → H2 → OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_logarithmic_two_point_R3_H2_R1_H2_R1.H1 := by
  intro h1 h2 a hlo hhi
  by_cases h : a ≤ 451
  · exact h1 a hlo h
  · exact h2 a (Nat.lt_of_not_ge h) hhi

end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_logarithmic_two_point_R3_H2_R1_H2_R1_H1_R1
