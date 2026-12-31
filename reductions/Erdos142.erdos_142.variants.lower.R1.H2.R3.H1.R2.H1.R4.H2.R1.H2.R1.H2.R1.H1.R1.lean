import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R4_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (304, 608] at k = 456.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R4_H2_R1_H2_R1_H2_R1_H1_R1

open Finset Real
open scoped Classical

def H1 : Prop :=
  ∀ k : ℕ, 304 < k → k ≤ 456 → ∃ C₁ c₁ ε : ℝ, 0 < C₁ ∧ 0 < c₁ ∧ 0 < ε ∧ ε ≤ 1 ∧
    ∀ (N d₀ : ℕ) (F : Finset ℕ), k ≤ N → d₀ ∈ Finset.Icc 1 N → F ⊆ Finset.Icc 1 N →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ F) →
      (∀ a : ℕ, ¬ ∀ i < k - 1, a + i * d₀ ∈ F) →
      (F.card : ℝ) ≤ C₁ * (N : ℝ) * Real.exp (-c₁ * Real.log (N : ℝ) ^ ε)

def H2 : Prop :=
  ∀ k : ℕ, 456 < k → k ≤ 608 → ∃ C₁ c₁ ε : ℝ, 0 < C₁ ∧ 0 < c₁ ∧ 0 < ε ∧ ε ≤ 1 ∧
    ∀ (N d₀ : ℕ) (F : Finset ℕ), k ≤ N → d₀ ∈ Finset.Icc 1 N → F ⊆ Finset.Icc 1 N →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ F) →
      (∀ a : ℕ, ¬ ∀ i < k - 1, a + i * d₀ ∈ F) →
      (F.card : ℝ) ≤ C₁ * (N : ℝ) * Real.exp (-c₁ * Real.log (N : ℝ) ^ ε)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R4_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 456
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R4_H2_R1_H2_R1_H2_R1_H1_R1
