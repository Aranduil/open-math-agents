import OMAReductions.R_Irrational_irrational_eulerMascheroniConstant_R2_H2_R1

-- Reduction Irrational.irrational_eulerMascheroniConstant.R2.H2.R1.H2.R1 of step Irrational.irrational_eulerMascheroniConstant.R2.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Irrational_irrational_eulerMascheroniConstant_R2_H2_R1_H2_R1


/-- First half. -/
def H1 : Prop :=
  ∀ (M : ℕ), M % 2 = 0 → M % 2 ≠ 0 → ∃ n : ℕ, M ≤ n ∧
    ∀ z : ℤ, let N := 16 * n.factorial
             (1 : ℚ) / 8 ≤ |(n.factorial : ℚ) * (2 * harmonic N - harmonic (N ^ 2)) - z|

/-- Second half. -/
def H2 : Prop :=
  ∀ (M : ℕ), M % 2 ≠ 0 → M % 2 ≠ 0 → ∃ n : ℕ, M ≤ n ∧
    ∀ z : ℤ, let N := 16 * n.factorial
             (1 : ℚ) / 8 ≤ |(n.factorial : ℚ) * (2 * harmonic N - harmonic (N ^ 2)) - z|

theorem main : H1 → H2 →
    OMA.R_Irrational_irrational_eulerMascheroniConstant_R2_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro M
  by_cases hc : M % 2 = 0
  · exact @h1 M hc
  · exact @h2 M hc

end OMA.R_Irrational_irrational_eulerMascheroniConstant_R2_H2_R1_H2_R1
