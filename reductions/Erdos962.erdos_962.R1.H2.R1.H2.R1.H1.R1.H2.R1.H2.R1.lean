import OMAReductions.R_Erdos962_erdos_962_R1_H2_R1_H2_R1_H1_R1_H2_R1

-- Reduction Erdos962.erdos_962.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1 of step Erdos962.erdos_962.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos962_erdos_962_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

open Filter Real

/-- First half. -/
def H1 : Prop :=
  ∀ (d : ℕ), d % 2 = 0 → d % 2 ≠ 0 → d % 2 ≠ 0 → 4 ≤ d → d ≤ 304 → ∀ᶠ n : ℕ in atTop, ∀ r : ℕ,
    Erdos962.Erdos962Prop n r →
    Real.log (r : ℝ) ≤ Real.rpow (Real.log (n : ℝ)) ((1 : ℝ) / 2 + (1 : ℝ) / (d : ℝ))

/-- Second half. -/
def H2 : Prop :=
  ∀ (d : ℕ), d % 2 ≠ 0 → d % 2 ≠ 0 → d % 2 ≠ 0 → 4 ≤ d → d ≤ 304 → ∀ᶠ n : ℕ in atTop, ∀ r : ℕ,
    Erdos962.Erdos962Prop n r →
    Real.log (r : ℝ) ≤ Real.rpow (Real.log (n : ℝ)) ((1 : ℝ) / 2 + (1 : ℝ) / (d : ℝ))

theorem main : H1 → H2 →
    OMA.R_Erdos962_erdos_962_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro d
  by_cases hc : d % 2 = 0
  · exact @h1 d hc
  · exact @h2 d hc

end OMA.R_Erdos962_erdos_962_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
