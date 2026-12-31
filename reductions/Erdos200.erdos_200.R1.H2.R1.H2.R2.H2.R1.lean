import OMAReductions.R_Erdos200_erdos_200_R1_H2_R1_H2_R2

-- Reduction Erdos200.erdos_200.R1.H2.R1.H2.R2.H2.R1 of step Erdos200.erdos_200.R1.H2.R1.H2.R2.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos200_erdos_200_R1_H2_R1_H2_R2_H2_R1

open OMA.R_Erdos200_erdos_200_R1_H2_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (r : ℕ), r % 2 = 0 → 1 ≤ r → ∃ L : ℕ, 2 ≤ L ∧
    ∀ a b k : ℕ, L ≤ k → k ≤ a → 0 < b → a.Coprime (primorial (k - 1)) →
      a + (k - 1) * (primorial (k - 1) * b) < 2 ^ (2 ^ r * k) →
      ∃ i < k, ∃ p : ℕ, p.Prime ∧ k ≤ p ∧
        p ∣ a + i * (primorial (k - 1) * b) ∧
        p * p ≤ a + i * (primorial (k - 1) * b)

/-- Second half. -/
def H2 : Prop :=
  ∀ (r : ℕ), r % 2 ≠ 0 → 1 ≤ r → ∃ L : ℕ, 2 ≤ L ∧
    ∀ a b k : ℕ, L ≤ k → k ≤ a → 0 < b → a.Coprime (primorial (k - 1)) →
      a + (k - 1) * (primorial (k - 1) * b) < 2 ^ (2 ^ r * k) →
      ∃ i < k, ∃ p : ℕ, p.Prime ∧ k ≤ p ∧
        p ∣ a + i * (primorial (k - 1) * b) ∧
        p * p ≤ a + i * (primorial (k - 1) * b)

theorem main : H1 → H2 →
    OMA.R_Erdos200_erdos_200_R1_H2_R1_H2_R2.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro r
  by_cases hc : r % 2 = 0
  · exact @h1 r hc
  · exact @h2 r hc

end OMA.R_Erdos200_erdos_200_R1_H2_R1_H2_R2_H2_R1
