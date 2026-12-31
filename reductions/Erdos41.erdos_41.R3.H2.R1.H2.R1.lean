import OMAReductions.R_Erdos41_erdos_41_R3_H2_R1

-- Reduction Erdos41.erdos_41.R3.H2.R1.H2.R1 of step Erdos41.erdos_41.R3.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos41_erdos_41_R3_H2_R1_H2_R1

open Filter Set

/-- First half. -/
def H1 : Prop :=
  ∀ (A : Set ℕ), A.Nonempty → 0 ∉ A → Erdos41.NtupleCondition A 3 → A.Infinite → ∀ k N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧
    k ^ 3 * (A ∩ Icc 1 N).ncard ^ 3 < N

/-- Second half. -/
def H2 : Prop :=
  ∀ (A : Set ℕ), ¬ A.Nonempty → 0 ∉ A → Erdos41.NtupleCondition A 3 → A.Infinite → ∀ k N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧
    k ^ 3 * (A ∩ Icc 1 N).ncard ^ 3 < N

theorem main : H1 → H2 →
    OMA.R_Erdos41_erdos_41_R3_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro A
  by_cases hc : A.Nonempty
  · exact @h1 A hc
  · exact @h2 A hc

end OMA.R_Erdos41_erdos_41_R3_H2_R1_H2_R1
