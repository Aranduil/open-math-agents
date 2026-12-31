import OMAReductions.R_Erdos972_erdos_972_R2_H1_R1

-- Reduction Erdos972.erdos_972.R2.H1.R1.H2.R1 of step Erdos972.erdos_972.R2.H1.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos972_erdos_972_R2_H1_R1_H2_R1


/-- First half. -/
def H1 : Prop :=
  ∀ (A : ℝ), A < 0 → 2 < A → ∃ B : ℕ, ∀ r : ℚ,
    B < r.den → 1 < (r : ℝ) → (r : ℝ) < A →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ r.den < p ∧
      4 * (p : ℝ) ≤ (r.den : ℝ)^2 ∧
      (q : ℝ) + 1/4 ≤ (r : ℝ) * p ∧ (r : ℝ) * p ≤ (q : ℝ) + 3/4

/-- Second half. -/
def H2 : Prop :=
  ∀ (A : ℝ), ¬ (A < 0) → 2 < A → ∃ B : ℕ, ∀ r : ℚ,
    B < r.den → 1 < (r : ℝ) → (r : ℝ) < A →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ r.den < p ∧
      4 * (p : ℝ) ≤ (r.den : ℝ)^2 ∧
      (q : ℝ) + 1/4 ≤ (r : ℝ) * p ∧ (r : ℝ) * p ≤ (q : ℝ) + 3/4

theorem main : H1 → H2 →
    OMA.R_Erdos972_erdos_972_R2_H1_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro A
  by_cases hc : A < 0
  · exact @h1 A hc
  · exact @h2 A hc

end OMA.R_Erdos972_erdos_972_R2_H1_R1_H2_R1
