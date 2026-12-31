import OMAReductions.R_Erdos972_erdos_972_R1_H2_R1_H2_R1

-- Reduction Erdos972.erdos_972.R1.H2.R1.H2.R1.H2.R1 of step Erdos972.erdos_972.R1.H2.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos972_erdos_972_R1_H2_R1_H2_R1_H2_R1


/-- First half. -/
def H1 : Prop :=
  ∀ (K N : ℕ), K % 2 = 0 → K % 2 ≠ 0 → {r : ℚ | 1 < r ∧ r < K ∧
    ¬ ∃ p q : ℕ, N ≤ p ∧ p.Prime ∧ q.Prime ∧ 4 * p ≤ r.den^2 ∧
      (q : ℚ) + 1/4 ≤ r * p ∧ r * p ≤ (q : ℚ) + 3/4}.Finite

/-- Second half. -/
def H2 : Prop :=
  ∀ (K N : ℕ), K % 2 ≠ 0 → K % 2 ≠ 0 → {r : ℚ | 1 < r ∧ r < K ∧
    ¬ ∃ p q : ℕ, N ≤ p ∧ p.Prime ∧ q.Prime ∧ 4 * p ≤ r.den^2 ∧
      (q : ℚ) + 1/4 ≤ r * p ∧ r * p ≤ (q : ℚ) + 3/4}.Finite

theorem main : H1 → H2 →
    OMA.R_Erdos972_erdos_972_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro K N
  by_cases hc : K % 2 = 0
  · exact @h1 K N hc
  · exact @h2 K N hc

end OMA.R_Erdos972_erdos_972_R1_H2_R1_H2_R1_H2_R1
