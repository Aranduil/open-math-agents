import OMAReductions.R_Erdos162_erdos_162_R1_H2_R1_H1_R1_H2_R1_H2_R1

-- Reduction Erdos162.erdos_162.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1 of step Erdos162.erdos_162.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos162_erdos_162_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

open Filter Topology SimpleGraph Finset

/-- First half. -/
def H1 : Prop :=
  ∀ (b : ℕ), b % 2 = 0 → b % 2 ≠ 0 → 300 < b → ∀ ε : ℝ, 0 < ε → ∃ᶠ a : ℕ in atTop,
    Real.log (diagonalRamsey (3^b * 2^a)) / ((3:ℝ)^b * 2^a) ≤
    Real.log (diagonalRamsey (3^(b+1) * 2^a)) / ((3:ℝ)^(b+1) * 2^a) + ε

/-- Second half. -/
def H2 : Prop :=
  ∀ (b : ℕ), b % 2 ≠ 0 → b % 2 ≠ 0 → 300 < b → ∀ ε : ℝ, 0 < ε → ∃ᶠ a : ℕ in atTop,
    Real.log (diagonalRamsey (3^b * 2^a)) / ((3:ℝ)^b * 2^a) ≤
    Real.log (diagonalRamsey (3^(b+1) * 2^a)) / ((3:ℝ)^(b+1) * 2^a) + ε

theorem main : H1 → H2 →
    OMA.R_Erdos162_erdos_162_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro b
  by_cases hc : b % 2 = 0
  · exact @h1 b hc
  · exact @h2 b hc

end OMA.R_Erdos162_erdos_162_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
