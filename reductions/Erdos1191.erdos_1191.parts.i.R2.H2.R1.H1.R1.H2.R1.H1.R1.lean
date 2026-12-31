import OMAReductions.R_Erdos1191_erdos_1191_parts_i_R2_H2_R1_H1_R1_H2_R1

/-!
Bisect H1 band (300, 600] at d = 450.
-/

namespace OMA.R_Erdos1191_erdos_1191_parts_i_R2_H2_R1_H1_R1_H2_R1_H1_R1

open Filter Set

def H1 : Prop :=
  ∀ d : ℕ, 300 < d → d ≤ 450 → ∃ C : ℕ, ∀ J j₀ : ℕ, J ≤ j₀ → C < 4 * j₀ →
    ∀ A : Set ℕ, A.Infinite → (∀ a ∈ A, 1 ≤ a) → IsSidon A →
      C * 2 ^ j₀ < (A ∩ Set.Icc 1 (2 ^ j₀)).ncard ^ 2 * j₀ →
      (∀ m T : ℕ, 1 ≤ T →
        (A ∩ Set.Icc 1 (2 ^ m)).ncard * ((A ∩ Set.Icc 1 (2 ^ m)).ncard - 1) +
        ∑ t ∈ Finset.Ico 1 T,
          (A ∩ Set.Ioc (t * 2 ^ m) ((t + 1) * 2 ^ m)).ncard *
          ((A ∩ Set.Ioc (t * 2 ^ m) ((t + 1) * 2 ^ m)).ncard - 1) ≤
          2 * {k : ℕ | 1 ≤ k ∧ k ≤ 2 ^ m ∧ ∃ a ∈ A, ∃ b ∈ A, b < a ∧ a - b = k}.ncard) →
      (∃ B : ℕ, ∀ j, j₀ ≤ j → (A ∩ Set.Icc 1 (2 ^ j)).ncard ^ 2 * j ≤ B * 2 ^ j) →
      ∃ j, J ≤ j ∧ d * (A ∩ Set.Icc 1 (2 ^ j)).ncard ^ 2 * j ≤ 2 ^ j

def H2 : Prop :=
  ∀ d : ℕ, 450 < d → d ≤ 600 → ∃ C : ℕ, ∀ J j₀ : ℕ, J ≤ j₀ → C < 4 * j₀ →
    ∀ A : Set ℕ, A.Infinite → (∀ a ∈ A, 1 ≤ a) → IsSidon A →
      C * 2 ^ j₀ < (A ∩ Set.Icc 1 (2 ^ j₀)).ncard ^ 2 * j₀ →
      (∀ m T : ℕ, 1 ≤ T →
        (A ∩ Set.Icc 1 (2 ^ m)).ncard * ((A ∩ Set.Icc 1 (2 ^ m)).ncard - 1) +
        ∑ t ∈ Finset.Ico 1 T,
          (A ∩ Set.Ioc (t * 2 ^ m) ((t + 1) * 2 ^ m)).ncard *
          ((A ∩ Set.Ioc (t * 2 ^ m) ((t + 1) * 2 ^ m)).ncard - 1) ≤
          2 * {k : ℕ | 1 ≤ k ∧ k ≤ 2 ^ m ∧ ∃ a ∈ A, ∃ b ∈ A, b < a ∧ a - b = k}.ncard) →
      (∃ B : ℕ, ∀ j, j₀ ≤ j → (A ∩ Set.Icc 1 (2 ^ j)).ncard ^ 2 * j ≤ B * 2 ^ j) →
      ∃ j, J ≤ j ∧ d * (A ∩ Set.Icc 1 (2 ^ j)).ncard ^ 2 * j ≤ 2 ^ j

theorem main : H1 → H2 → OMA.R_Erdos1191_erdos_1191_parts_i_R2_H2_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 d hlo hhi
  by_cases h : d ≤ 450
  · exact h1 d hlo h
  · exact h2 d (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos1191_erdos_1191_parts_i_R2_H2_R1_H1_R1_H2_R1_H1_R1
