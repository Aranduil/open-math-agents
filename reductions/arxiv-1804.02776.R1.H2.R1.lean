import OMAReductions.R_arxiv_1804_02776_R1

-- Reduction arxiv-1804.02776.R1.H2.R1 of step arxiv-1804.02776.R1.H2
-- Credit: @adavidzh


namespace OMA.R_arxiv_1804_02776_R1_H2_R1

open scoped BigOperators
open Classical
open OMA.R_arxiv_1804_02776_R1

/-- First half. -/
def H1 : Prop :=
  ∃ (k : ℕ), k % 2 = 0 ∧ ∃ (c : ℝ) (N₂ : ℕ), 4 ≤ k ∧ 0 < c ∧ c < 1 ∧ k + 2 ≤ N₂ ∧
    ∀ n : ℕ, N₂ ≤ n →
      ∀ w : OMA.S_arxiv_1804_02776.Permutation n → ℝ,
        (∀ σ, 0 ≤ w σ) → (∀ σ, w σ = w σ⁻¹) →
        w 1 = 0 → (∑ σ, w σ) = 1 →
        ¬ (∀ σ τ, w (τ * σ * τ⁻¹) = w σ) →
        0 < min (OMA.S_arxiv_1804_02776.tupleGap k w false)
          (OMA.S_arxiv_1804_02776.tupleGap k w true) →
        OMA.S_arxiv_1804_02776.regularGap w ≤
          min (OMA.S_arxiv_1804_02776.tupleGap k w false)
            (OMA.S_arxiv_1804_02776.tupleGap k w true) →
        c * min (OMA.S_arxiv_1804_02776.tupleGap k w false)
          (OMA.S_arxiv_1804_02776.tupleGap k w true) ≤
            OMA.S_arxiv_1804_02776.regularGap w

-- Part 1: Character properties of permutationSign

/-- Second half. -/
def H2 : Prop :=
  ∃ (k : ℕ), k % 2 ≠ 0 ∧ ∃ (c : ℝ) (N₂ : ℕ), 4 ≤ k ∧ 0 < c ∧ c < 1 ∧ k + 2 ≤ N₂ ∧
    ∀ n : ℕ, N₂ ≤ n →
      ∀ w : OMA.S_arxiv_1804_02776.Permutation n → ℝ,
        (∀ σ, 0 ≤ w σ) → (∀ σ, w σ = w σ⁻¹) →
        w 1 = 0 → (∑ σ, w σ) = 1 →
        ¬ (∀ σ τ, w (τ * σ * τ⁻¹) = w σ) →
        0 < min (OMA.S_arxiv_1804_02776.tupleGap k w false)
          (OMA.S_arxiv_1804_02776.tupleGap k w true) →
        OMA.S_arxiv_1804_02776.regularGap w ≤
          min (OMA.S_arxiv_1804_02776.tupleGap k w false)
            (OMA.S_arxiv_1804_02776.tupleGap k w true) →
        c * min (OMA.S_arxiv_1804_02776.tupleGap k w false)
          (OMA.S_arxiv_1804_02776.tupleGap k w true) ≤
            OMA.S_arxiv_1804_02776.regularGap w

-- Part 1: Character properties of permutationSign

theorem main : H1 → H2 →
    OMA.R_arxiv_1804_02776_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨k, _hc, hrest⟩
  exact ⟨k, hrest⟩

end OMA.R_arxiv_1804_02776_R1_H2_R1
