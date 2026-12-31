import OMAReductions.R_Erdos141_erdos_141_R1_H2_R2_H1_R1_H2_R1

-- Reduction Erdos141.erdos_141.R1.H2.R2.H1.R1.H2.R1.H2.R1 of step Erdos141.erdos_141.R1.H2.R2.H1.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos141_erdos_141_R1_H2_R2_H1_R1_H2_R1_H2_R1

open Finset

/-- First half. -/
def H1 : Prop :=
  ∀ (k M : ℕ) (b : ℕ → ℕ), k % 2 = 0 → k % 2 ≠ 0 → 0 < k → 0 < M → StrictMono b →
    (∀ p : ℕ, p.Prime → ∃ t : ℕ, ∀ i < k, ¬ p ∣ b i + M * t) →
    ∃ (X : ℕ) (T : Finset ℕ), k * (Nat.sqrt X * Nat.log 2 X) < T.card ∧
      ∀ t ∈ T, 2 ≤ t ∧ ∀ i < k, b i + M * t ≤ X ∧ IsPrimePow (b i + M * t)

/-- Second half. -/
def H2 : Prop :=
  ∀ (k M : ℕ) (b : ℕ → ℕ), k % 2 ≠ 0 → k % 2 ≠ 0 → 0 < k → 0 < M → StrictMono b →
    (∀ p : ℕ, p.Prime → ∃ t : ℕ, ∀ i < k, ¬ p ∣ b i + M * t) →
    ∃ (X : ℕ) (T : Finset ℕ), k * (Nat.sqrt X * Nat.log 2 X) < T.card ∧
      ∀ t ∈ T, 2 ≤ t ∧ ∀ i < k, b i + M * t ≤ X ∧ IsPrimePow (b i + M * t)

theorem main : H1 → H2 →
    OMA.R_Erdos141_erdos_141_R1_H2_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k M b
  by_cases hc : k % 2 = 0
  · exact @h1 k M b hc
  · exact @h2 k M b hc

end OMA.R_Erdos141_erdos_141_R1_H2_R2_H1_R1_H2_R1_H2_R1
