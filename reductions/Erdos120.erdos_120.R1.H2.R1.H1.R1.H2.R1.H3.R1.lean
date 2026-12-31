import OMAReductions.R_Erdos120_erdos_120_R1_H2_R1_H1_R1_H2_R1

-- Reduction Erdos120.erdos_120.R1.H2.R1.H1.R1.H2.R1.H3.R1 of step Erdos120.erdos_120.R1.H2.R1.H1.R1.H2.R1.H3
-- Credit: @adavidzh


namespace OMA.R_Erdos120_erdos_120_R1_H2_R1_H1_R1_H2_R1_H3_R1

open MeasureTheory
open OMA.R_Erdos120_erdos_120_R1_H2_R1_H1_R1_H2_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (v : ℕ → ℝ), Function.Injective v → (∀ n, 0 < v n) → (∀ n, 2 * v (n + 1) ≤ v n) →
    ∀ (B : ℕ) (δ : ℝ), 0 < B → 0 < δ →
    ∃ (M L N : ℕ) (S : Finset ℤ) (E : Finset (ℤ × ℤ)), 0 < M ∧
      (L : ℝ) * S.card ≤ δ * M ∧
      (2 * B * M + 1) * (M + 1) * E.card ^ L < (M * M) ^ L ∧
      ∀ j x : ℤ, (M : ℝ) ≤ |(j : ℝ)| → |(j : ℝ)| ≤ 2 * B * (M : ℝ) →
        0 ≤ (x : ℝ) → (x : ℝ) ≤ 3 * M → (j, x) ∉ E →
        ∃ i : ℕ, i < N ∧ x + ⌊(j : ℝ) * (v i - v 0)⌋ ∈ S

/-- Second half. -/
def H2 : Prop :=
  ∀ (v : ℕ → ℝ), ¬ Function.Injective v → (∀ n, 0 < v n) → (∀ n, 2 * v (n + 1) ≤ v n) →
    ∀ (B : ℕ) (δ : ℝ), 0 < B → 0 < δ →
    ∃ (M L N : ℕ) (S : Finset ℤ) (E : Finset (ℤ × ℤ)), 0 < M ∧
      (L : ℝ) * S.card ≤ δ * M ∧
      (2 * B * M + 1) * (M + 1) * E.card ^ L < (M * M) ^ L ∧
      ∀ j x : ℤ, (M : ℝ) ≤ |(j : ℝ)| → |(j : ℝ)| ≤ 2 * B * (M : ℝ) →
        0 ≤ (x : ℝ) → (x : ℝ) ≤ 3 * M → (j, x) ∉ E →
        ∃ i : ℕ, i < N ∧ x + ⌊(j : ℝ) * (v i - v 0)⌋ ∈ S

theorem main : H1 → H2 →
    OMA.R_Erdos120_erdos_120_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro v
  by_cases hc : Function.Injective v
  · exact @h1 v hc
  · exact @h2 v hc

end OMA.R_Erdos120_erdos_120_R1_H2_R1_H1_R1_H2_R1_H3_R1
