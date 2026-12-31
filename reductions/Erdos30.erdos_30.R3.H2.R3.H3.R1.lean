import OMAReductions.R_Erdos30_erdos_30_R3_H2_R3

-- Reduction Erdos30.erdos_30.R3.H2.R3.H3.R1 of step Erdos30.erdos_30.R3.H2.R3.H3
-- Credit: @adavidzh


namespace OMA.R_Erdos30_erdos_30_R3_H2_R3_H3_R1

open Filter
open OMA.R_Erdos30_erdos_30_R3_H2_R3

/-- First half. -/
def H1 : Prop :=
  ∀ (s : ℝ), s < 0 → 0 < s → ∃ K : ℕ, ∀ m : ℕ, K ≤ m →
    ∀ B C : Finset ℕ, B ⊆ Finset.Icc 1 ((2 * m) ^ 2) → C ⊆ Finset.Icc 1 ((2 * m) ^ 2) →
      B.card = C.card → (∀ b ∈ B, ∀ c ∈ C, b < c) →
      IsSidon (B : Set ℕ) → IsSidon (C : Set ℕ) →
      Set.InjOn (fun p : ℕ × ℕ ↦ p.1 + p.2) (↑(B ×ˢ C) : Set (ℕ × ℕ)) →
      (B.card : ℝ) ≤ m + (m : ℝ) ^ s

/-- Second half. -/
def H2 : Prop :=
  ∀ (s : ℝ), ¬ (s < 0) → 0 < s → ∃ K : ℕ, ∀ m : ℕ, K ≤ m →
    ∀ B C : Finset ℕ, B ⊆ Finset.Icc 1 ((2 * m) ^ 2) → C ⊆ Finset.Icc 1 ((2 * m) ^ 2) →
      B.card = C.card → (∀ b ∈ B, ∀ c ∈ C, b < c) →
      IsSidon (B : Set ℕ) → IsSidon (C : Set ℕ) →
      Set.InjOn (fun p : ℕ × ℕ ↦ p.1 + p.2) (↑(B ×ˢ C) : Set (ℕ × ℕ)) →
      (B.card : ℝ) ≤ m + (m : ℝ) ^ s

theorem main : H1 → H2 →
    OMA.R_Erdos30_erdos_30_R3_H2_R3.H3 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro s
  by_cases hc : s < 0
  · exact @h1 s hc
  · exact @h2 s hc

end OMA.R_Erdos30_erdos_30_R3_H2_R3_H3_R1
