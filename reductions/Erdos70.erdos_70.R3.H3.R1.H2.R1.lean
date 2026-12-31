import OMAReductions.R_Erdos70_erdos_70_R3_H3_R1

-- Reduction Erdos70.erdos_70.R3.H3.R1.H2.R1 of step Erdos70.erdos_70.R3.H3.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos70_erdos_70_R3_H3_R1_H2_R1

open Ordinal Cardinal

/-- First half. -/
def H1 : Prop :=
  ∀ (β : Ordinal.{0}), Nonempty (Ordinal.{0}) → β.card ≤ Cardinal.aleph0 → Ordinal.omega0 * 2 < β →
    ∀ (n : ℕ), 4 ≤ n → Odd n → Erdos70.RealCardinalRamsey3 β n

/-- Second half. -/
def H2 : Prop :=
  ∀ (β : Ordinal.{0}), ¬ Nonempty (Ordinal.{0}) → β.card ≤ Cardinal.aleph0 → Ordinal.omega0 * 2 < β →
    ∀ (n : ℕ), 4 ≤ n → Odd n → Erdos70.RealCardinalRamsey3 β n

theorem main : H1 → H2 →
    OMA.R_Erdos70_erdos_70_R3_H3_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro β
  by_cases hc : Nonempty (Ordinal.{0})
  · exact @h1 β hc
  · exact @h2 β hc

end OMA.R_Erdos70_erdos_70_R3_H3_R1_H2_R1
