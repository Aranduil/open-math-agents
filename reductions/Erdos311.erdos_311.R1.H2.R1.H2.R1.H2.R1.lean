import OMAReductions.R_Erdos311_erdos_311_R1_H2_R1_H2_R1

-- Reduction Erdos311.erdos_311.R1.H2.R1.H2.R1.H2.R1 of step Erdos311.erdos_311.R1.H2.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos311_erdos_311_R1_H2_R1_H2_R1_H2_R1

open Filter

/-- First half. -/
def H1 : Prop :=
  ∀ (b η : ℝ), b < 0 → 0 < b → 0 < η → ∀ᶠ n : ℕ in atTop,
    (∃ A ⊆ Finset.Icc 1 n, (∀ S ⊆ A, (∑ j ∈ S, (1 : ℚ) / j) ≠ 1) ∧
      |1 - ((∑ j ∈ A, (1 : ℚ) / j : ℚ) : ℝ)| < Real.exp (-(b + η) * (n : ℝ))) →
    ∀ M : ℕ, n ≤ M → M ≤ 2 * n →
      ∃ B ⊆ Finset.Icc 1 M, (∀ S ⊆ B, (∑ j ∈ S, (1 : ℚ) / j) ≠ 1) ∧
        |1 - ((∑ j ∈ B, (1 : ℚ) / j : ℚ) : ℝ)| < Real.exp (-b * (M : ℝ))

/-- Second half. -/
def H2 : Prop :=
  ∀ (b η : ℝ), ¬ (b < 0) → 0 < b → 0 < η → ∀ᶠ n : ℕ in atTop,
    (∃ A ⊆ Finset.Icc 1 n, (∀ S ⊆ A, (∑ j ∈ S, (1 : ℚ) / j) ≠ 1) ∧
      |1 - ((∑ j ∈ A, (1 : ℚ) / j : ℚ) : ℝ)| < Real.exp (-(b + η) * (n : ℝ))) →
    ∀ M : ℕ, n ≤ M → M ≤ 2 * n →
      ∃ B ⊆ Finset.Icc 1 M, (∀ S ⊆ B, (∑ j ∈ S, (1 : ℚ) / j) ≠ 1) ∧
        |1 - ((∑ j ∈ B, (1 : ℚ) / j : ℚ) : ℝ)| < Real.exp (-b * (M : ℝ))

theorem main : H1 → H2 →
    OMA.R_Erdos311_erdos_311_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro b η
  by_cases hc : b < 0
  · exact @h1 b η hc
  · exact @h2 b η hc

end OMA.R_Erdos311_erdos_311_R1_H2_R1_H2_R1_H2_R1
