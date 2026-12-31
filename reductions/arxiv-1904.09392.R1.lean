import OMAStatements.S_arxiv_1904_09392

-- Reduction arxiv-1904.09392.R1 of Rational Approximations to Certain Algebraic Numbers
-- Credit: @adavidzh

namespace OMA.R_arxiv_1904_09392_R1
open OMA.S_arxiv_1904_09392

/-- First half. -/
def H1 : Prop :=
  ∀ (θ : ℝ), θ < 0 → IsAlgebraic ℚ θ → 3 ≤ (minpoly ℚ θ).natDegree →
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ (p : ℤ) (q : ℕ), 0 < q →
      C / (q : ℝ) < |(p : ℝ) - (q : ℝ) * θ|

/-- Second half. -/
def H2 : Prop :=
  ∀ (θ : ℝ), ¬ (θ < 0) → IsAlgebraic ℚ θ → 3 ≤ (minpoly ℚ θ).natDegree →
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ (p : ℤ) (q : ℕ), 0 < q →
      C / (q : ℝ) < |(p : ℝ) - (q : ℝ) * θ|

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_1904_09392.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro θ
  by_cases hc : θ < 0
  · exact @h1 θ hc
  · exact @h2 θ hc

end OMA.R_arxiv_1904_09392_R1
