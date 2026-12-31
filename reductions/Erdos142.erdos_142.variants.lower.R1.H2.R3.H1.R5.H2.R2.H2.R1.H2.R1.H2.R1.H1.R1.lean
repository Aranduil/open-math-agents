import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R5_H2_R2_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (304, 608] at k = 456.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R5_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1

open Erdos142 Finset Real
open scoped Classical
open OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R5_H2_R2 hiding H1 H2 main

def H1 : Prop :=
  ∀ k : ℕ, 304 < k → k ≤ 456 → ∃ γ ε : ℝ, 0 < γ ∧ 0 < ε ∧ ε < 1 ∧ ∃ N₀ : ℕ,
    ∀ n : ℕ, N₀ ≤ n →
      let N := (2 * n) ^ k
      let r := 2 ^ (k - 2) * n ^ (k - 1)
      ((((Finset.Icc 1 N).powersetCard r).filter
        (fun S : Finset ℕ => ((k : ℕ∞) ≤ 1 ∨ ¬ ∃ a₇ d₇ : ℕ, 0 < d₇ ∧ ∀ i₇ : ℕ, (i₇ : ℕ∞) < (k : ℕ∞) → a₇ + i₇ * d₇ ∈ (S : Set ℕ)))).card : ℝ) ≤
        Real.exp (-γ * (r : ℝ) * Real.log (n : ℝ) ^ ε) * (N.choose r : ℝ)

def H2 : Prop :=
  ∀ k : ℕ, 456 < k → k ≤ 608 → ∃ γ ε : ℝ, 0 < γ ∧ 0 < ε ∧ ε < 1 ∧ ∃ N₀ : ℕ,
    ∀ n : ℕ, N₀ ≤ n →
      let N := (2 * n) ^ k
      let r := 2 ^ (k - 2) * n ^ (k - 1)
      ((((Finset.Icc 1 N).powersetCard r).filter
        (fun S : Finset ℕ => ((k : ℕ∞) ≤ 1 ∨ ¬ ∃ a₇ d₇ : ℕ, 0 < d₇ ∧ ∀ i₇ : ℕ, (i₇ : ℕ∞) < (k : ℕ∞) → a₇ + i₇ * d₇ ∈ (S : Set ℕ)))).card : ℝ) ≤
        Real.exp (-γ * (r : ℝ) * Real.log (n : ℝ) ^ ε) * (N.choose r : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R5_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 456
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R5_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1
