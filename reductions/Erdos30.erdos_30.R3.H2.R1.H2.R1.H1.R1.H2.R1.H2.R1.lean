import OMAReductions.R_Erdos30_erdos_30_R3_H2_R1_H2_R1_H1_R1_H2_R1

-- Reduction Erdos30.erdos_30.R3.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1 of step Erdos30.erdos_30.R3.H2.R1.H2.R1.H1.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos30_erdos_30_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1


/-- First half. -/
def H1 : Prop :=
  ∀ (ε : ℝ), ε < 0 → ¬ (ε < 0) → 0 < ε → (21 : ℝ) / 40 < ε → ε < 1 → ∃ K : ℕ, ∀ m : ℕ, K ≤ m →
    ∃ p : ℕ, p.Prime ∧ p ≤ m ∧ (m : ℝ) - (m : ℝ) ^ ε ≤ (p : ℝ)

/-- Second half. -/
def H2 : Prop :=
  ∀ (ε : ℝ), ¬ (ε < 0) → ¬ (ε < 0) → 0 < ε → (21 : ℝ) / 40 < ε → ε < 1 → ∃ K : ℕ, ∀ m : ℕ, K ≤ m →
    ∃ p : ℕ, p.Prime ∧ p ≤ m ∧ (m : ℝ) - (m : ℝ) ^ ε ≤ (p : ℝ)

theorem main : H1 → H2 →
    OMA.R_Erdos30_erdos_30_R3_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro ε
  by_cases hc : ε < 0
  · exact @h1 ε hc
  · exact @h2 ε hc

end OMA.R_Erdos30_erdos_30_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
