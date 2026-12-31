import OMAReductions.R_Erdos141_erdos_141_R1_H2_R1_H1_R2_H2_R1_H2_R1

-- Reduction Erdos141.erdos_141.R1.H2.R1.H1.R2.H2.R1.H2.R1.H2.R1 of step Erdos141.erdos_141.R1.H2.R1.H1.R2.H2.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos141_erdos_141_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1

open OMA.R_Erdos141_erdos_141_R1_H2_R1_H1_R2

/-- First half. -/
def H1 : Prop :=
  ∀ (k d a M : ℕ), k % 2 = 0 → k % 2 ≠ 0 → k % 2 ≠ 0 → 11 ≤ k → 0 < d → 0 < M →
    (∀ q : ℕ, q.Prime → ∃ b : ℕ, ∀ i < k, ¬ q ∣ b + i * d) →
    (∀ i < k, Nat.Coprime (a + i * d) M) →
    ∃ x : ℕ, M < a + M * x ∧ ∀ i < k, (a + M * x + i * d).Prime

/-- Second half. -/
def H2 : Prop :=
  ∀ (k d a M : ℕ), k % 2 ≠ 0 → k % 2 ≠ 0 → k % 2 ≠ 0 → 11 ≤ k → 0 < d → 0 < M →
    (∀ q : ℕ, q.Prime → ∃ b : ℕ, ∀ i < k, ¬ q ∣ b + i * d) →
    (∀ i < k, Nat.Coprime (a + i * d) M) →
    ∃ x : ℕ, M < a + M * x ∧ ∀ i < k, (a + M * x + i * d).Prime

theorem main : H1 → H2 →
    OMA.R_Erdos141_erdos_141_R1_H2_R1_H1_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k d a M
  by_cases hc : k % 2 = 0
  · exact @h1 k d a M hc
  · exact @h2 k d a M hc

end OMA.R_Erdos141_erdos_141_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1
