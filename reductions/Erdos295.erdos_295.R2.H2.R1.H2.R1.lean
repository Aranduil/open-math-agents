import OMAReductions.R_Erdos295_erdos_295_R2_H2_R1

-- Reduction Erdos295.erdos_295.R2.H2.R1.H2.R1 of step Erdos295.erdos_295.R2.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos295_erdos_295_R2_H2_R1_H2_R1

open Filter Erdos295

/-- First half. -/
def H1 : Prop :=
  ∀ (C : ℝ), C < 0 → 0 < C → ∃ B : ℝ, ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop,
    (k N : ℝ) - (Real.exp 1 - 1) * N ≤ C →
    ∃ (Y : ℕ) (S : Finset ℕ), N ≤ Y ∧ (∀ y ∈ S, N ≤ y ∧ y ≤ Y) ∧
      (∑ y ∈ S, 1 / (y : ℝ)) = 1 ∧ (S.card : ℝ) ≤ k N + B ∧
      Real.log (3 * (Y : ℝ)) ≤ δ * N

/-- Second half. -/
def H2 : Prop :=
  ∀ (C : ℝ), ¬ (C < 0) → 0 < C → ∃ B : ℝ, ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop,
    (k N : ℝ) - (Real.exp 1 - 1) * N ≤ C →
    ∃ (Y : ℕ) (S : Finset ℕ), N ≤ Y ∧ (∀ y ∈ S, N ≤ y ∧ y ≤ Y) ∧
      (∑ y ∈ S, 1 / (y : ℝ)) = 1 ∧ (S.card : ℝ) ≤ k N + B ∧
      Real.log (3 * (Y : ℝ)) ≤ δ * N

theorem main : H1 → H2 →
    OMA.R_Erdos295_erdos_295_R2_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro C
  by_cases hc : C < 0
  · exact @h1 C hc
  · exact @h2 C hc

end OMA.R_Erdos295_erdos_295_R2_H2_R1_H2_R1
