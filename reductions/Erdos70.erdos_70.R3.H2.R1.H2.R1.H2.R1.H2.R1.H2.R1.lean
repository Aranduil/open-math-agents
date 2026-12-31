import OMAReductions.R_Erdos70_erdos_70_R3_H2_R1_H2_R1_H2_R1_H2_R1

-- Reduction Erdos70.erdos_70.R3.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 of step Erdos70.erdos_70.R3.H2.R1.H2.R1.H2.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos70_erdos_70_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Ordinal

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → n % 2 ≠ 0 → n % 2 ≠ 0 → n % 2 ≠ 0 → 2 ≤ n → Odd n → Erdos70.RealCardinalRamsey3 (ω * 2) n

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → n % 2 ≠ 0 → n % 2 ≠ 0 → n % 2 ≠ 0 → 2 ≤ n → Odd n → Erdos70.RealCardinalRamsey3 (ω * 2) n

theorem main : H1 → H2 →
    OMA.R_Erdos70_erdos_70_R3_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_Erdos70_erdos_70_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
