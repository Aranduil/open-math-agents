import OMAReductions.R_Erdos200_erdos_200_R1_H2_R1_H2_R1_H2_R1

-- Reduction Erdos200.erdos_200.R1.H2.R1.H2.R1.H2.R1.H2.R1 of step Erdos200.erdos_200.R1.H2.R1.H2.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos200_erdos_200_R1_H2_R1_H2_R1_H2_R1_H2_R1


/-- First half. -/
def H1 : Prop :=
  ∀ (C : ℕ), C % 2 = 0 → C % 2 ≠ 0 → 1 ≤ C → ∃ M : ℕ, ∀ m d : ℕ, M ≤ m → 0 < d → d < 2 ^ (C * m) →
    ∀ S : Finset ℕ, (∀ x ∈ S, x < 2 ^ (C * m) ∧
      ∀ j < m, ∀ p : ℕ, p.Prime → p ≤ m * m → ¬ p ∣ x + j * d) →
    S.card < m

/-- Second half. -/
def H2 : Prop :=
  ∀ (C : ℕ), C % 2 ≠ 0 → C % 2 ≠ 0 → 1 ≤ C → ∃ M : ℕ, ∀ m d : ℕ, M ≤ m → 0 < d → d < 2 ^ (C * m) →
    ∀ S : Finset ℕ, (∀ x ∈ S, x < 2 ^ (C * m) ∧
      ∀ j < m, ∀ p : ℕ, p.Prime → p ≤ m * m → ¬ p ∣ x + j * d) →
    S.card < m

theorem main : H1 → H2 →
    OMA.R_Erdos200_erdos_200_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro C
  by_cases hc : C % 2 = 0
  · exact @h1 C hc
  · exact @h2 C hc

end OMA.R_Erdos200_erdos_200_R1_H2_R1_H2_R1_H2_R1_H2_R1
