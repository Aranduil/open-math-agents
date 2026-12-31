import OMAReductions.R_Erdos423_erdos_423_R2

-- Reduction Erdos423.erdos_423.R2.H2.R1 of step Erdos423.erdos_423.R2.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos423_erdos_423_R2_H2_R1

open Finset BigOperators Filter Asymptotics

/-- First half. -/
def H1 : Prop :=
  ∀ (a : ℕ → ℕ), Function.Injective a → Erdos423.IsHofstadterSeq a → ∀ k : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    (k + 1) * a n ≤ (k + 2) * n ∧ k * n ≤ (k + 1) * a n

/-- Second half. -/
def H2 : Prop :=
  ∀ (a : ℕ → ℕ), ¬ Function.Injective a → Erdos423.IsHofstadterSeq a → ∀ k : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    (k + 1) * a n ≤ (k + 2) * n ∧ k * n ≤ (k + 1) * a n

theorem main : H1 → H2 →
    OMA.R_Erdos423_erdos_423_R2.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro a
  by_cases hc : Function.Injective a
  · exact @h1 a hc
  · exact @h2 a hc

end OMA.R_Erdos423_erdos_423_R2_H2_R1
