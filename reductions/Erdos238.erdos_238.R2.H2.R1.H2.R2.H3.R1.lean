import OMAReductions.R_Erdos238_erdos_238_R2_H2_R1_H2_R2

-- Reduction Erdos238.erdos_238.R2.H2.R1.H2.R2.H3.R1 of step Erdos238.erdos_238.R2.H2.R1.H2.R2.H3
-- Credit: @adavidzh


namespace OMA.R_Erdos238_erdos_238_R2_H2_R1_H2_R2_H3_R1


/-- First half. -/
def H1 : Prop :=
  ∀ (A b : ℕ), A % 2 = 0 → 1 ≤ A → 1 ≤ b → ∃ C : ℕ, ∀ t : ℕ, 2 ≤ t → ∃ N : ℕ, ∀ n ≥ N,
    (2 : ℝ) ^ n ≤ (C : ℝ) * ∑ j ∈ Finset.range (2 ^ n),
      ((t : ℝ)⁻¹) ^ ((Finset.range (A * n)).filter (fun i => primeGap (j + i) ≤ b)).card

/-- Second half. -/
def H2 : Prop :=
  ∀ (A b : ℕ), A % 2 ≠ 0 → 1 ≤ A → 1 ≤ b → ∃ C : ℕ, ∀ t : ℕ, 2 ≤ t → ∃ N : ℕ, ∀ n ≥ N,
    (2 : ℝ) ^ n ≤ (C : ℝ) * ∑ j ∈ Finset.range (2 ^ n),
      ((t : ℝ)⁻¹) ^ ((Finset.range (A * n)).filter (fun i => primeGap (j + i) ≤ b)).card

theorem main : H1 → H2 →
    OMA.R_Erdos238_erdos_238_R2_H2_R1_H2_R2.H3 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro A b
  by_cases hc : A % 2 = 0
  · exact @h1 A b hc
  · exact @h2 A b hc

end OMA.R_Erdos238_erdos_238_R2_H2_R1_H2_R2_H3_R1
