import OMAStatements.S_g_computational_kesten_stigum

-- Reduction g-computational-kesten-stigum.R1 of Computational Kesten–Stigum threshold
-- Credit: @adavidzh

namespace OMA.R_g_computational_kesten_stigum_R1
open OMA.S_g_computational_kesten_stigum

/-- First half. -/
def H1 : Prop :=
  ¬ ∃ (q : ℕ), q % 2 = 0 ∧ ∃ (a b : ℚ) (δ : ℝ) (m : ℕ) (M : Machine m) (K d N : ℕ), 5 ≤ q ∧ 0 < b ∧ b < a ∧ 0 < δ ∧
    (a - b)^2 < (q : ℚ) * (a + ((q - 1 : ℕ) : ℚ) * b) ∧
    0 < K ∧ valid M q K d ∧
    ∀ n : ℕ, N ≤ n → 1 ≤ n → a ≤ (n : ℚ) →
      1 / (q : ℝ) + δ ≤ expected M q a b n (K * (n + 1)^d)

/-- Second half. -/
def H2 : Prop :=
  ¬ ∃ (q : ℕ), q % 2 ≠ 0 ∧ ∃ (a b : ℚ) (δ : ℝ) (m : ℕ) (M : Machine m) (K d N : ℕ), 5 ≤ q ∧ 0 < b ∧ b < a ∧ 0 < δ ∧
    (a - b)^2 < (q : ℚ) * (a + ((q - 1 : ℕ) : ℚ) * b) ∧
    0 < K ∧ valid M q K d ∧
    ∀ n : ℕ, N ≤ n → 1 ≤ n → a ≤ (n : ℚ) →
      1 / (q : ℝ) + δ ≤ expected M q a b n (K * (n + 1)^d)

theorem main : H1 → H2 →
    type_of% @OMA.S_g_computational_kesten_stigum.main := by
  intro h1 h2 h
  dsimp only [H1, H2] at h1 h2
  rcases h with ⟨q, hrest⟩
  by_cases hc : q % 2 = 0
  · exact h1 ⟨q, hc, hrest⟩
  · exact h2 ⟨q, hc, hrest⟩

end OMA.R_g_computational_kesten_stigum_R1
