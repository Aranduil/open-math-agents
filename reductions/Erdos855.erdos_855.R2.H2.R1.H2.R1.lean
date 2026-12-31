import OMAReductions.R_Erdos855_erdos_855_R2_H2_R1

-- Reduction Erdos855.erdos_855.R2.H2.R1.H2.R1 of step Erdos855.erdos_855.R2.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos855_erdos_855_R2_H2_R1_H2_R1

open Filter
open scoped Nat.Prime
open OMA.R_Erdos855_erdos_855_R2_H2_R1

/-- First half. -/
def H1 : Prop :=
  ∃ (K : ℕ), K % 2 = 0 ∧ ∀ k i : ℕ, K ≤ k → 2*k < i →
  (∀ j : ℕ, k ≤ j → j < i →
      (Nat.nth Nat.Prime (i+k) - Nat.nth Nat.Prime i) < (Nat.nth Nat.Prime (j+k) - Nat.nth Nat.Prime j)) →
  (∀ j : ℕ, i < j →
      (Nat.nth Nat.Prime (i+k) - Nat.nth Nat.Prime i) ≤ (Nat.nth Nat.Prime (j+k) - Nat.nth Nat.Prime j)) →
  Nat.nth Nat.Prime k - 1 ≤ (Nat.nth Nat.Prime (i+k) - Nat.nth Nat.Prime i)

/-- Second half. -/
def H2 : Prop :=
  ∃ (K : ℕ), K % 2 ≠ 0 ∧ ∀ k i : ℕ, K ≤ k → 2*k < i →
  (∀ j : ℕ, k ≤ j → j < i →
      (Nat.nth Nat.Prime (i+k) - Nat.nth Nat.Prime i) < (Nat.nth Nat.Prime (j+k) - Nat.nth Nat.Prime j)) →
  (∀ j : ℕ, i < j →
      (Nat.nth Nat.Prime (i+k) - Nat.nth Nat.Prime i) ≤ (Nat.nth Nat.Prime (j+k) - Nat.nth Nat.Prime j)) →
  Nat.nth Nat.Prime k - 1 ≤ (Nat.nth Nat.Prime (i+k) - Nat.nth Nat.Prime i)

theorem main : H1 → H2 →
    OMA.R_Erdos855_erdos_855_R2_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨K, _hc, hrest⟩
  exact ⟨K, hrest⟩

end OMA.R_Erdos855_erdos_855_R2_H2_R1_H2_R1
