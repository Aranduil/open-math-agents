import OMAReductions.R_Erdos1191_erdos_1191_parts_i_R2_H2_R2_H1_R1_H2_R1_H2_R1

/-!
Refine H2 at d = 1200.
-/

namespace OMA.R_Erdos1191_erdos_1191_parts_i_R2_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1

open Set

def H1 : Prop :=
  ∀ d : ℕ, 600 < d → d ≤ 1200 → ∃ C : ℕ, ∀ j₀ : ℕ, 1 ≤ j₀ → ∃ K' ≥ j₀, ∀ S : Finset ℕ,
    (S : Set ℕ) ⊆ Set.Icc 1 (2 ^ K') → IsSidon (S : Set ℕ) →
    4 * ((S : Set ℕ) ∩ Icc 1 (2 ^ j₀)).ncard ^ 2 ≤ 2 ^ j₀ →
    C * 2 ^ j₀ < ((S : Set ℕ) ∩ Icc 1 (2 ^ j₀)).ncard ^ 2 * j₀ →
    ∃ j ∈ Finset.Icc j₀ K', d * ((S : Set ℕ) ∩ Icc 1 (2 ^ j)).ncard ^ 2 * j ≤ 2 ^ j

def H2 : Prop :=
  ∀ d : ℕ, 1200 < d → ∃ C : ℕ, ∀ j₀ : ℕ, 1 ≤ j₀ → ∃ K' ≥ j₀, ∀ S : Finset ℕ,
    (S : Set ℕ) ⊆ Set.Icc 1 (2 ^ K') → IsSidon (S : Set ℕ) →
    4 * ((S : Set ℕ) ∩ Icc 1 (2 ^ j₀)).ncard ^ 2 ≤ 2 ^ j₀ →
    C * 2 ^ j₀ < ((S : Set ℕ) ∩ Icc 1 (2 ^ j₀)).ncard ^ 2 * j₀ →
    ∃ j ∈ Finset.Icc j₀ K', d * ((S : Set ℕ) ∩ Icc 1 (2 ^ j)).ncard ^ 2 * j ≤ 2 ^ j

theorem main : H1 → H2 → OMA.R_Erdos1191_erdos_1191_parts_i_R2_H2_R2_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 d hlo
  by_cases h : d ≤ 1200
  · exact h1 d hlo h
  · exact h2 d (Nat.lt_of_not_ge h)

end OMA.R_Erdos1191_erdos_1191_parts_i_R2_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1
