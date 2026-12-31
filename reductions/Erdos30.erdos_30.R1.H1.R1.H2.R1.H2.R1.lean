import OMAReductions.R_Erdos30_erdos_30_R1_H1_R1_H2_R1

-- Reduction Erdos30.erdos_30.R1.H1.R1.H2.R1.H2.R1 of step Erdos30.erdos_30.R1.H1.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos30_erdos_30_R1_H1_R1_H2_R1_H2_R1

open Filter
open OMA.R_Erdos30_erdos_30_R1_H1_R1_H2_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (ε : ℝ), ε < 0 → 0 < ε → ε < (1 : ℝ) / 2 → ∀ᶠ n : ℕ in Filter.atTop,
    Chebyshev.psi ((n : ℝ) - (n : ℝ) ^ ε) < Chebyshev.psi (n : ℝ)

/-- Second half. -/
def H2 : Prop :=
  ∀ (ε : ℝ), ¬ (ε < 0) → 0 < ε → ε < (1 : ℝ) / 2 → ∀ᶠ n : ℕ in Filter.atTop,
    Chebyshev.psi ((n : ℝ) - (n : ℝ) ^ ε) < Chebyshev.psi (n : ℝ)

theorem main : H1 → H2 →
    OMA.R_Erdos30_erdos_30_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro ε
  by_cases hc : ε < 0
  · exact @h1 ε hc
  · exact @h2 ε hc

end OMA.R_Erdos30_erdos_30_R1_H1_R1_H2_R1_H2_R1
