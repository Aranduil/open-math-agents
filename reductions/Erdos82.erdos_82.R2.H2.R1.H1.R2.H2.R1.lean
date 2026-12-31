import OMAReductions.R_Erdos82_erdos_82_R2_H2_R1_H1_R2

-- Reduction Erdos82.erdos_82.R2.H2.R1.H1.R2.H2.R1 of step Erdos82.erdos_82.R2.H2.R1.H1.R2.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos82_erdos_82_R2_H2_R1_H1_R2_H2_R1

open SimpleGraph Finset Filter
open scoped Classical
open OMA.R_Erdos82_erdos_82_R2_H2_R1_H1_R2

/-- First half. -/
def H1 : Prop :=
  ∀ (C L : ℕ), C % 2 = 0 → 8 ≤ C → 1 ≤ L → ∃ R : ℕ, ∀ k : ℕ, R ≤ k →
    ∀ n : ℕ, ∀ G : SimpleGraph (Fin n), ∀ Y : Finset (Fin n), Y.card = C * 2^k →
      (∀ T ⊆ Y, G.IsClique T ∨ G.IsIndepSet T → T.card < L*(k+1)) →
      (∀ u ∈ Y, ∀ v ∈ Y, u ≠ v → ∀ a b : Bool,
        2^k ≤ (Y.filter fun z => z ≠ u ∧ z ≠ v ∧
          (G.Adj u z ↔ a = true) ∧ (G.Adj v z ↔ b = true)).card) →
      ∃ S ⊆ Y, L*(k+1) ≤ S.card ∧
        ∃ d : ℕ, ∀ u ∈ S, (S.filter fun v => G.Adj u v).card = d

/-- Second half. -/
def H2 : Prop :=
  ∀ (C L : ℕ), C % 2 ≠ 0 → 8 ≤ C → 1 ≤ L → ∃ R : ℕ, ∀ k : ℕ, R ≤ k →
    ∀ n : ℕ, ∀ G : SimpleGraph (Fin n), ∀ Y : Finset (Fin n), Y.card = C * 2^k →
      (∀ T ⊆ Y, G.IsClique T ∨ G.IsIndepSet T → T.card < L*(k+1)) →
      (∀ u ∈ Y, ∀ v ∈ Y, u ≠ v → ∀ a b : Bool,
        2^k ≤ (Y.filter fun z => z ≠ u ∧ z ≠ v ∧
          (G.Adj u z ↔ a = true) ∧ (G.Adj v z ↔ b = true)).card) →
      ∃ S ⊆ Y, L*(k+1) ≤ S.card ∧
        ∃ d : ℕ, ∀ u ∈ S, (S.filter fun v => G.Adj u v).card = d

theorem main : H1 → H2 →
    OMA.R_Erdos82_erdos_82_R2_H2_R1_H1_R2.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro C L
  by_cases hc : C % 2 = 0
  · exact @h1 C L hc
  · exact @h2 C L hc

end OMA.R_Erdos82_erdos_82_R2_H2_R1_H1_R2_H2_R1
