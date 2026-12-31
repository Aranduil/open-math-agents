import OMAReductions.R_Green68_green_68_R1_H2_R1_H2_R1

-- Reduction Green68.green_68.R1.H2.R1.H2.R1.H2.R1 of step Green68.green_68.R1.H2.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Green68_green_68_R1_H2_R1_H2_R1_H2_R1

open Green68

/-- First half. -/
def H1 : Prop :=
  ∀ (ε : ℝ), ε < 0 → 0 < ε → 0 < ε → ε < 1 → ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
    ∀ A : Finset (Fin 2 → ZMod p), MeetsLinesInAtMost 2 A →
      (1 : ℝ) / 2 * p < (A.card : ℝ) ∧ (A.card : ℝ) ≤ (44 : ℝ) / 45 * p + 8 / 9 →
        ∃ F : MvPolynomial (Fin 2) (ZMod p), F ≠ 0 ∧ F.totalDegree ≤ 3 ∧
          (numOffCurve F A : ℝ) ≤ ε * p

/-- Second half. -/
def H2 : Prop :=
  ∀ (ε : ℝ), ¬ (ε < 0) → 0 < ε → 0 < ε → ε < 1 → ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
    ∀ A : Finset (Fin 2 → ZMod p), MeetsLinesInAtMost 2 A →
      (1 : ℝ) / 2 * p < (A.card : ℝ) ∧ (A.card : ℝ) ≤ (44 : ℝ) / 45 * p + 8 / 9 →
        ∃ F : MvPolynomial (Fin 2) (ZMod p), F ≠ 0 ∧ F.totalDegree ≤ 3 ∧
          (numOffCurve F A : ℝ) ≤ ε * p

theorem main : H1 → H2 →
    OMA.R_Green68_green_68_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro ε
  by_cases hc : ε < 0
  · exact @h1 ε hc
  · exact @h2 ε hc

end OMA.R_Green68_green_68_R1_H2_R1_H2_R1_H2_R1
