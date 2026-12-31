import OMAStatements.S_explicit_vertex_expanders

-- Reduction explicit-vertex-expanders.R1 of Explicit vertex expanders with expansion d−2−δ
-- Credit: @adavidzh

namespace OMA.R_explicit_vertex_expanders_R1
open OMA.S_explicit_vertex_expanders

/-- First half. -/
def H1 : Prop :=
  ∀ (δ : ℝ), δ < 0 → 0 < δ → ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∃ η : ℝ, 0 < η ∧ η < 1 / 2 ∧
      ∃ (n : ℕ → ℕ) (G : ∀ j, Fin (n j) → Fin (n j) → Bool) (g : List Bool → List Bool),
        StrictMono n ∧ PolyTimeFun g ∧
        ∀ j, g (unary (n j)) = encodeGraph (G j) ∧ IsRegularSimple d (G j) ∧
          ∀ S : Finset (Fin (n j)), 1 ≤ S.card → (S.card : ℝ) ≤ η * n j →
            ((d : ℝ) - 2 - δ) * S.card ≤ (outerBoundary (G j) S).card

/-- Second half. -/
def H2 : Prop :=
  ∀ (δ : ℝ), ¬ (δ < 0) → 0 < δ → ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∃ η : ℝ, 0 < η ∧ η < 1 / 2 ∧
      ∃ (n : ℕ → ℕ) (G : ∀ j, Fin (n j) → Fin (n j) → Bool) (g : List Bool → List Bool),
        StrictMono n ∧ PolyTimeFun g ∧
        ∀ j, g (unary (n j)) = encodeGraph (G j) ∧ IsRegularSimple d (G j) ∧
          ∀ S : Finset (Fin (n j)), 1 ≤ S.card → (S.card : ℝ) ≤ η * n j →
            ((d : ℝ) - 2 - δ) * S.card ≤ (outerBoundary (G j) S).card

theorem main : H1 → H2 →
    type_of% @OMA.S_explicit_vertex_expanders.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro δ
  by_cases hc : δ < 0
  · exact @h1 δ hc
  · exact @h2 δ hc

end OMA.R_explicit_vertex_expanders_R1
