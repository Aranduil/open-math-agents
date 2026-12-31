import OMAStatements.S_g_lpn_polynomial_time

-- Reduction g-lpn-polynomial-time.R1 of Learning parity with noise in polynomial time
-- Credit: @adavidzh

namespace OMA.R_g_lpn_polynomial_time_R1
open OMA.S_g_lpn_polynomial_time

/-- First half. -/
def H1 : Prop :=
  ∀ (η : ℝ), η < 0 → 0 < η → η < 1 / 2 →
      ∃ (f : List Bool → List Bool) (p q : Polynomial ℕ),
        (∃ machine : Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
          (id : List Bool → List Bool) f,
          ∀ k, Finite (machine.tm.Γ k)) ∧
        ∀ n : ℕ, 1 ≤ n →
          ∀ s : Fin n → Bool,
            (2 / 3 : ℝ) ≤ lpnSuccessProb η f n (p.eval n) (q.eval n) s

/-- Second half. -/
def H2 : Prop :=
  ∀ (η : ℝ), ¬ (η < 0) → 0 < η → η < 1 / 2 →
      ∃ (f : List Bool → List Bool) (p q : Polynomial ℕ),
        (∃ machine : Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
          (id : List Bool → List Bool) f,
          ∀ k, Finite (machine.tm.Γ k)) ∧
        ∀ n : ℕ, 1 ≤ n →
          ∀ s : Fin n → Bool,
            (2 / 3 : ℝ) ≤ lpnSuccessProb η f n (p.eval n) (q.eval n) s

theorem main : H1 → H2 →
    type_of% @OMA.S_g_lpn_polynomial_time.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro η
  by_cases hc : η < 0
  · exact @h1 η hc
  · exact @h2 η hc

end OMA.R_g_lpn_polynomial_time_R1
