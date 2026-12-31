import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R6_H2_R2_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (304, 608] at k = 456.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R6_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1

open Erdos142 Finset Real
open scoped Classical
open OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R6_H2_R2 hiding H1 H2 main

def H1 : Prop :=
  ∀ k : ℕ, 304 < k → k ≤ 456 → ∃ C₀ c₀ ε : ℝ, 0 < C₀ ∧ 0 < c₀ ∧ 0 < ε ∧ ε ≤ 1 ∧
    ∀ (m : ℕ) (S : Finset ℕ), 1 ≤ m → S ⊆ Finset.Icc 1 (2 ^ m) →
      ((k : ℕ∞) ≤ 1 ∨ ¬ ∃ a₇ d₇ : ℕ, 0 < d₇ ∧ ∀ i₇ : ℕ, (i₇ : ℕ∞) < (k : ℕ∞) → a₇ + i₇ * d₇ ∈ (S : Set ℕ)) →
      4 * 2 ^ m < S.card ^ 2 →
      (∃ W : Finset ℕ, ∃ D d₁ : ℕ,
        W ⊆ Finset.Icc 1 (2 ^ m) ∧ 1 ≤ D ∧ D ≤ 2 ^ m ∧ d₁ ∈ W ∧
        S.card ^ 2 ≤ 6 * (m + 1) * W.card * D ∧
        D ≤ (S.filter (fun x => x + d₁ ∈ S)).card ∧
        (S.filter (fun x => x + d₁ ∈ S)).card < 2 * D ∧
        (∀ a : ℕ, ¬ ∀ i < k - 1, a + i * d₁ ∈ S.filter (fun x => x + d₁ ∈ S)) ∧
        S.card * D ≤
          6 * (m + 1) * ∑ d₂ ∈ W, (S.filter (fun x => x + d₁ ∈ S ∧ x + d₂ ∈ S)).card) →
      (S.card : ℝ) ≤ C₀ * (2 : ℝ) ^ m * Real.exp (-c₀ * (m : ℝ) ^ ε)

def H2 : Prop :=
  ∀ k : ℕ, 456 < k → k ≤ 608 → ∃ C₀ c₀ ε : ℝ, 0 < C₀ ∧ 0 < c₀ ∧ 0 < ε ∧ ε ≤ 1 ∧
    ∀ (m : ℕ) (S : Finset ℕ), 1 ≤ m → S ⊆ Finset.Icc 1 (2 ^ m) →
      ((k : ℕ∞) ≤ 1 ∨ ¬ ∃ a₇ d₇ : ℕ, 0 < d₇ ∧ ∀ i₇ : ℕ, (i₇ : ℕ∞) < (k : ℕ∞) → a₇ + i₇ * d₇ ∈ (S : Set ℕ)) →
      4 * 2 ^ m < S.card ^ 2 →
      (∃ W : Finset ℕ, ∃ D d₁ : ℕ,
        W ⊆ Finset.Icc 1 (2 ^ m) ∧ 1 ≤ D ∧ D ≤ 2 ^ m ∧ d₁ ∈ W ∧
        S.card ^ 2 ≤ 6 * (m + 1) * W.card * D ∧
        D ≤ (S.filter (fun x => x + d₁ ∈ S)).card ∧
        (S.filter (fun x => x + d₁ ∈ S)).card < 2 * D ∧
        (∀ a : ℕ, ¬ ∀ i < k - 1, a + i * d₁ ∈ S.filter (fun x => x + d₁ ∈ S)) ∧
        S.card * D ≤
          6 * (m + 1) * ∑ d₂ ∈ W, (S.filter (fun x => x + d₁ ∈ S ∧ x + d₂ ∈ S)).card) →
      (S.card : ℝ) ≤ C₀ * (2 : ℝ) ^ m * Real.exp (-c₀ * (m : ℝ) ^ ε)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R6_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 456
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R6_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1
