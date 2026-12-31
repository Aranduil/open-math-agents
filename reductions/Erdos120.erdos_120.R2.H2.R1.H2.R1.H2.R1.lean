import OMAReductions.R_Erdos120_erdos_120_R2_H2_R1_H2_R1

-- Reduction Erdos120.erdos_120.R2.H2.R1.H2.R1.H2.R1 of step Erdos120.erdos_120.R2.H2.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos120_erdos_120_R2_H2_R1_H2_R1_H2_R1

open Filter Topology MeasureTheory Erdos120

/-- First half. -/
def H1 : Prop :=
  ∀ (b : ℕ → ℝ), Function.Injective b → StrictAnti b → (∀ n, 0 < b n) → b 0 = 1 →
    (∀ n, b (n + 1) ≤ (1 / 2) * b n) →
    Tendsto (fun n => b (n + 1) / b n) atTop (𝓝 0) →
    (∃ η : ℝ, 0 < η ∧ ∀ R : ℕ, 1 ≤ R → ∃ N₀ : ℕ, 16 ≤ N₀ ∧
      ∀ k₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∃ u v : ℕ, k₀ ≤ u ∧ u + R ≤ v ∧ v ≤ k₀ + N ∧
          ((Real.log (N : ℝ)) ^ η) ^ (v - u) < b u / b v) →
    ∀ m : ℕ, ∃ Q N : ℕ, ∃ S : Finset ℤ, m + 1 ≤ Q ∧
      16 * 2 ^ m * S.card ≤ Q ∧
      ∀ i j : ℤ, (Q : ℝ) ≤ (m + 1 : ℝ) * |(i : ℝ)| →
        |(i : ℝ)| ≤ 3 * Q → 0 ≤ j → j ≤ (Q : ℤ) →
        ∃ n : ℕ, n ≤ N ∧ j + ⌊(i : ℝ) * (b n - 1)⌋ ∈ S

/-- Second half. -/
def H2 : Prop :=
  ∀ (b : ℕ → ℝ), ¬ Function.Injective b → StrictAnti b → (∀ n, 0 < b n) → b 0 = 1 →
    (∀ n, b (n + 1) ≤ (1 / 2) * b n) →
    Tendsto (fun n => b (n + 1) / b n) atTop (𝓝 0) →
    (∃ η : ℝ, 0 < η ∧ ∀ R : ℕ, 1 ≤ R → ∃ N₀ : ℕ, 16 ≤ N₀ ∧
      ∀ k₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∃ u v : ℕ, k₀ ≤ u ∧ u + R ≤ v ∧ v ≤ k₀ + N ∧
          ((Real.log (N : ℝ)) ^ η) ^ (v - u) < b u / b v) →
    ∀ m : ℕ, ∃ Q N : ℕ, ∃ S : Finset ℤ, m + 1 ≤ Q ∧
      16 * 2 ^ m * S.card ≤ Q ∧
      ∀ i j : ℤ, (Q : ℝ) ≤ (m + 1 : ℝ) * |(i : ℝ)| →
        |(i : ℝ)| ≤ 3 * Q → 0 ≤ j → j ≤ (Q : ℤ) →
        ∃ n : ℕ, n ≤ N ∧ j + ⌊(i : ℝ) * (b n - 1)⌋ ∈ S

theorem main : H1 → H2 →
    OMA.R_Erdos120_erdos_120_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro b
  by_cases hc : Function.Injective b
  · exact @h1 b hc
  · exact @h2 b hc

end OMA.R_Erdos120_erdos_120_R2_H2_R1_H2_R1_H2_R1
