import OMAReductions.R_Erdos1003_erdos_1003_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Reduction Erdos1003.erdos_1003.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 of step Erdos1003.erdos_1003.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos1003_erdos_1003_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1


/-- First half. -/
def H1 : Prop :=
  ∀ (N : ℕ), N % 2 = 0 → N % 2 ≠ 0 → N % 2 ≠ 0 → ∃ a b g x y d t : ℕ,
  N ≤ a ∧ 0 < d ∧ a.totient = g * y ∧ b.totient = g * x ∧
  a * x = b * y + d ∧ b = a + 1 + d * t ∧
  (x * t + 1).Prime ∧ ¬ (x * t + 1) ∣ a ∧
  (y * t + 1).Prime ∧ ¬ (y * t + 1) ∣ b

/-- Second half. -/
def H2 : Prop :=
  ∀ (N : ℕ), N % 2 ≠ 0 → N % 2 ≠ 0 → N % 2 ≠ 0 → ∃ a b g x y d t : ℕ,
  N ≤ a ∧ 0 < d ∧ a.totient = g * y ∧ b.totient = g * x ∧
  a * x = b * y + d ∧ b = a + 1 + d * t ∧
  (x * t + 1).Prime ∧ ¬ (x * t + 1) ∣ a ∧
  (y * t + 1).Prime ∧ ¬ (y * t + 1) ∣ b

theorem main : H1 → H2 →
    OMA.R_Erdos1003_erdos_1003_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro N
  by_cases hc : N % 2 = 0
  · exact @h1 N hc
  · exact @h2 N hc

end OMA.R_Erdos1003_erdos_1003_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
