import OMAStatements.S_g_tensor_pca_threshold

-- Reduction g-tensor-pca-threshold.R1 of Computational threshold for tensor PCA
-- Credit: @adavidzh

namespace OMA.R_g_tensor_pca_threshold_R1
open OMA.S_g_tensor_pca_threshold
open MeasureTheory ProbabilityTheory

/-- First half. -/
def H1 : Prop :=
  ∀ (ε : ℚ) (c : ℝ), Nonempty (ℚ) → 0 < ε → ε < 1 / 4 → 0 < c → c < 1 →
    ∀ (q : ℕ) (M : Machine q) (B a : ℕ), 1 ≤ B → 1 ≤ a → bounded M B a →
      ∀ N : ℕ, 2 ≤ N → ∃ n : ℕ, N ≤ n ∧ success M ε c n (B * n^a) < 2 / 3

/-- Second half. -/
def H2 : Prop :=
  ∀ (ε : ℚ) (c : ℝ), ¬ Nonempty (ℚ) → 0 < ε → ε < 1 / 4 → 0 < c → c < 1 →
    ∀ (q : ℕ) (M : Machine q) (B a : ℕ), 1 ≤ B → 1 ≤ a → bounded M B a →
      ∀ N : ℕ, 2 ≤ N → ∃ n : ℕ, N ≤ n ∧ success M ε c n (B * n^a) < 2 / 3

theorem main : H1 → H2 →
    type_of% @OMA.S_g_tensor_pca_threshold.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro ε c
  by_cases hc : Nonempty (ℚ)
  · exact @h1 ε c hc
  · exact @h2 ε c hc

end OMA.R_g_tensor_pca_threshold_R1
