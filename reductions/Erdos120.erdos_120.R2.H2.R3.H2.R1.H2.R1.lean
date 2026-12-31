import OMAReductions.R_Erdos120_erdos_120_R2_H2_R3_H2_R1

-- Reduction Erdos120.erdos_120.R2.H2.R3.H2.R1.H2.R1 of step Erdos120.erdos_120.R2.H2.R3.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos120_erdos_120_R2_H2_R3_H2_R1_H2_R1

open Filter Topology
open OMA.R_Erdos120_erdos_120_R2_H2_R3_H2_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (b : ℕ → ℝ), Function.Injective b → StrictAnti b → (∀ n, 0 < b n) → b 0 = 1 →
    (∀ n, b (n + 1) ≤ (1 / 2) * b n) →
    Tendsto (fun n => b (n + 1) / b n) atTop (𝓝 0) →
    ∀ s δ : ℝ, 0 < s → 0 < δ →
      ∃ (M Q : ℕ) (A E : Finset ℕ), 1 ≤ Q ∧ (M : ℝ) * s ≤ Q ∧
        (A.card : ℝ) ≤ δ * M ∧ E.card * E.card < M ∧
        ∀ x : ℕ, x < M → x ∉ E → ∀ j : ℕ, j < Q → ∃ n : ℕ,
          (x + Nat.floor ((M : ℝ) * (1 + (j : ℝ) / Q) * s * b n)) % M ∈ A

/-- Second half. -/
def H2 : Prop :=
  ∀ (b : ℕ → ℝ), ¬ Function.Injective b → StrictAnti b → (∀ n, 0 < b n) → b 0 = 1 →
    (∀ n, b (n + 1) ≤ (1 / 2) * b n) →
    Tendsto (fun n => b (n + 1) / b n) atTop (𝓝 0) →
    ∀ s δ : ℝ, 0 < s → 0 < δ →
      ∃ (M Q : ℕ) (A E : Finset ℕ), 1 ≤ Q ∧ (M : ℝ) * s ≤ Q ∧
        (A.card : ℝ) ≤ δ * M ∧ E.card * E.card < M ∧
        ∀ x : ℕ, x < M → x ∉ E → ∀ j : ℕ, j < Q → ∃ n : ℕ,
          (x + Nat.floor ((M : ℝ) * (1 + (j : ℝ) / Q) * s * b n)) % M ∈ A

theorem main : H1 → H2 →
    OMA.R_Erdos120_erdos_120_R2_H2_R3_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro b
  by_cases hc : Function.Injective b
  · exact @h1 b hc
  · exact @h2 b hc

end OMA.R_Erdos120_erdos_120_R2_H2_R3_H2_R1_H2_R1
