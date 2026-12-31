import OMAReductions.R_Green68_green_68_R1_H2_R2

-- Reduction Green68.green_68.R1.H2.R2.H2.R1 of step Green68.green_68.R1.H2.R2.H2
-- Credit: @adavidzh


namespace OMA.R_Green68_green_68_R1_H2_R2_H2_R1

open Green68 MvPolynomial

/-- First half. -/
def H1 : Prop :=
  ∀ (δ : ℝ), δ < 0 → 0 < δ → ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
  ∀ A : Finset (Fin 2 → ZMod p), MeetsLinesInAtMost 2 A →
    (A.card : ℝ) ≤ (44 : ℝ) / 45 * p + 8 / 9 → ∀ M : Finset (Finset (Fin 2 → ZMod p)),
    (∀ B ∈ M, B ⊆ A ∧ B.card = 10 ∧ ¬∃ F : MvPolynomial (Fin 2) (ZMod p),
      F ≠ 0 ∧ F.totalDegree ≤ 3 ∧ ∀ x ∈ B, eval x F = 0) →
    (M : Set (Finset (Fin 2 → ZMod p))).PairwiseDisjoint id → (M.card : ℝ) ≤ δ * p

/-- Second half. -/
def H2 : Prop :=
  ∀ (δ : ℝ), ¬ (δ < 0) → 0 < δ → ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
  ∀ A : Finset (Fin 2 → ZMod p), MeetsLinesInAtMost 2 A →
    (A.card : ℝ) ≤ (44 : ℝ) / 45 * p + 8 / 9 → ∀ M : Finset (Finset (Fin 2 → ZMod p)),
    (∀ B ∈ M, B ⊆ A ∧ B.card = 10 ∧ ¬∃ F : MvPolynomial (Fin 2) (ZMod p),
      F ≠ 0 ∧ F.totalDegree ≤ 3 ∧ ∀ x ∈ B, eval x F = 0) →
    (M : Set (Finset (Fin 2 → ZMod p))).PairwiseDisjoint id → (M.card : ℝ) ≤ δ * p

theorem main : H1 → H2 →
    OMA.R_Green68_green_68_R1_H2_R2.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro δ
  by_cases hc : δ < 0
  · exact @h1 δ hc
  · exact @h2 δ hc

end OMA.R_Green68_green_68_R1_H2_R2_H2_R1
