import OMAReductions.R_Erdos1191_erdos_1191_parts_i_R2_H2_R2_H1_R1_H2_R1_H2_R1

/-!
Bisect H1 band (300, 600] at d = 450.
-/

namespace OMA.R_Erdos1191_erdos_1191_parts_i_R2_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1

open Set

def H1 : Prop :=
  ∀ d : ℕ, 300 < d → d ≤ 450 → ∃ C : ℕ, ∀ j₀ : ℕ, 1 ≤ j₀ → ∃ K' ≥ j₀, ∀ S : Finset ℕ,
    (S : Set ℕ) ⊆ Set.Icc 1 (2 ^ K') → IsSidon (S : Set ℕ) →
    4 * ((S : Set ℕ) ∩ Icc 1 (2 ^ j₀)).ncard ^ 2 ≤ 2 ^ j₀ →
    C * 2 ^ j₀ < ((S : Set ℕ) ∩ Icc 1 (2 ^ j₀)).ncard ^ 2 * j₀ →
    ∃ j ∈ Finset.Icc j₀ K', d * ((S : Set ℕ) ∩ Icc 1 (2 ^ j)).ncard ^ 2 * j ≤ 2 ^ j

def H2 : Prop :=
  ∀ d : ℕ, 450 < d → d ≤ 600 → ∃ C : ℕ, ∀ j₀ : ℕ, 1 ≤ j₀ → ∃ K' ≥ j₀, ∀ S : Finset ℕ,
    (S : Set ℕ) ⊆ Set.Icc 1 (2 ^ K') → IsSidon (S : Set ℕ) →
    4 * ((S : Set ℕ) ∩ Icc 1 (2 ^ j₀)).ncard ^ 2 ≤ 2 ^ j₀ →
    C * 2 ^ j₀ < ((S : Set ℕ) ∩ Icc 1 (2 ^ j₀)).ncard ^ 2 * j₀ →
    ∃ j ∈ Finset.Icc j₀ K', d * ((S : Set ℕ) ∩ Icc 1 (2 ^ j)).ncard ^ 2 * j ≤ 2 ^ j

theorem main : H1 → H2 → OMA.R_Erdos1191_erdos_1191_parts_i_R2_H2_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 d hlo hhi
  by_cases h : d ≤ 450
  · exact h1 d hlo h
  · exact h2 d (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos1191_erdos_1191_parts_i_R2_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1
