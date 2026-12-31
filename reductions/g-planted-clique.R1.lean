import OMAStatements.S_g_planted_clique

-- Reduction g-planted-clique.R1 of Planted clique conjecture
-- Credit: @adavidzh

namespace OMA.R_g_planted_clique_R1
open OMA.S_g_planted_clique

/-- First half. -/
def H1 : Prop :=
  ∀ (δ : ℝ), δ < 0 → 0 < δ → ∀ (A : List Bool → Bool) (R : Polynomial ℕ), PolyTimeBool A →
    ¬ ∃ N₀ : ℕ, ∀ n ≥ N₀,
      1 / 3 ≤ |pPlanted A R n ⌊(n : ℝ) ^ ((1 : ℝ) / 2 - δ)⌋₊ - pNull A R n|

/-- Second half. -/
def H2 : Prop :=
  ∀ (δ : ℝ), ¬ (δ < 0) → 0 < δ → ∀ (A : List Bool → Bool) (R : Polynomial ℕ), PolyTimeBool A →
    ¬ ∃ N₀ : ℕ, ∀ n ≥ N₀,
      1 / 3 ≤ |pPlanted A R n ⌊(n : ℝ) ^ ((1 : ℝ) / 2 - δ)⌋₊ - pNull A R n|

theorem main : H1 → H2 →
    type_of% @OMA.S_g_planted_clique.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro δ
  by_cases hc : δ < 0
  · exact @h1 δ hc
  · exact @h2 δ hc

end OMA.R_g_planted_clique_R1
