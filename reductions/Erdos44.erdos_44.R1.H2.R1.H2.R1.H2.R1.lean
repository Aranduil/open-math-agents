import OMAReductions.R_Erdos44_erdos_44_R1_H2_R1_H2_R1

-- Reduction Erdos44.erdos_44.R1.H2.R1.H2.R1.H2.R1 of step Erdos44.erdos_44.R1.H2.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos44_erdos_44_R1_H2_R1_H2_R1_H2_R1

open Finset

/-- First half. -/
def H1 : Prop :=
  ∀ (A : Finset ℕ) (t : ℕ), A.Nonempty → 0 ∉ A → 3 ≤ A.card →
  (∀ a ∈ A, a < t) → IsSidon ((insert t A : Finset ℕ) : Set ℕ) →
  (∀ δ : ℝ, 0 < δ → ∀ L : ℕ, ∃ M ≥ L, ∃ S : Finset ℕ,
    S ⊆ Icc 1 M ∧ A ⊆ S ∧ IsSidon (S : Set ℕ) ∧ (1 - δ) * Real.sqrt M ≤ S.card) →
  ∀ n : ℕ, 1 ≤ n → ∀ K : ℕ, ∃ k ≥ K, ∃ S E : Finset ℕ,
    S ⊆ Icc 1 (k^2) ∧ A ⊆ S ∧ IsSidon (S : Set ℕ) ∧
    n * k ≤ n * S.card + k ∧ n * E.card ≤ k ∧
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, t < b → t < c → t + a = b + c → a ∈ E

/-- Second half. -/
def H2 : Prop :=
  ∀ (A : Finset ℕ) (t : ℕ), ¬ A.Nonempty → 0 ∉ A → 3 ≤ A.card →
  (∀ a ∈ A, a < t) → IsSidon ((insert t A : Finset ℕ) : Set ℕ) →
  (∀ δ : ℝ, 0 < δ → ∀ L : ℕ, ∃ M ≥ L, ∃ S : Finset ℕ,
    S ⊆ Icc 1 M ∧ A ⊆ S ∧ IsSidon (S : Set ℕ) ∧ (1 - δ) * Real.sqrt M ≤ S.card) →
  ∀ n : ℕ, 1 ≤ n → ∀ K : ℕ, ∃ k ≥ K, ∃ S E : Finset ℕ,
    S ⊆ Icc 1 (k^2) ∧ A ⊆ S ∧ IsSidon (S : Set ℕ) ∧
    n * k ≤ n * S.card + k ∧ n * E.card ≤ k ∧
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, t < b → t < c → t + a = b + c → a ∈ E

theorem main : H1 → H2 →
    OMA.R_Erdos44_erdos_44_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro A t
  by_cases hc : A.Nonempty
  · exact @h1 A t hc
  · exact @h2 A t hc

end OMA.R_Erdos44_erdos_44_R1_H2_R1_H2_R1_H2_R1
