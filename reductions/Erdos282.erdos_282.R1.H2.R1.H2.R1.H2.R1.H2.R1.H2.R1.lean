import OMAReductions.R_Erdos282_erdos_282_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Reduction Erdos282.erdos_282.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 of step Erdos282.erdos_282.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos282_erdos_282_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Filter
open Finset

/-- First half. -/
def H1 : Prop :=
  ∀ (a b : ℕ), a % 2 = 0 → a % 2 ≠ 0 → a % 2 ≠ 0 → a % 3 ≠ 0 → 0 < a → a < b → Odd b → Nat.Coprime a b → Odd a →
    ∃ t : ℕ, Erdos282.greedyUnitFractionRem {n | Odd n} ((a : ℚ) / (b : ℚ)) t = 0

/-- Second half. -/
def H2 : Prop :=
  ∀ (a b : ℕ), a % 2 ≠ 0 → a % 2 ≠ 0 → a % 2 ≠ 0 → a % 3 ≠ 0 → 0 < a → a < b → Odd b → Nat.Coprime a b → Odd a →
    ∃ t : ℕ, Erdos282.greedyUnitFractionRem {n | Odd n} ((a : ℚ) / (b : ℚ)) t = 0

theorem main : H1 → H2 →
    OMA.R_Erdos282_erdos_282_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro a b
  by_cases hc : a % 2 = 0
  · exact @h1 a b hc
  · exact @h2 a b hc

end OMA.R_Erdos282_erdos_282_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
