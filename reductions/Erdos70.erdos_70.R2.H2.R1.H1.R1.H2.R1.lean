import OMAReductions.R_Erdos70_erdos_70_R2_H2_R1_H1_R1

-- Reduction Erdos70.erdos_70.R2.H2.R1.H1.R1.H2.R1 of step Erdos70.erdos_70.R2.H2.R1.H1.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos70_erdos_70_R2_H2_R1_H1_R1_H2_R1

open Filter
open Finset
open Ordinal
open Cardinal

/-- First half. -/
def H1 : Prop :=
  ∀ (β : Ordinal.{0}) (n : ℕ), Nonempty (Ordinal.{0}) → n % 3 ≠ 0 → Ordinal.omega0 * 2 + 1 < β →
    β.card ≤ Cardinal.aleph0 → 4 ≤ n → Even n →
    Erdos70.OrdinalCardinalRamsey3 (Cardinal.aleph 1).ord β n

/-- Second half. -/
def H2 : Prop :=
  ∀ (β : Ordinal.{0}) (n : ℕ), ¬ Nonempty (Ordinal.{0}) → n % 3 ≠ 0 → Ordinal.omega0 * 2 + 1 < β →
    β.card ≤ Cardinal.aleph0 → 4 ≤ n → Even n →
    Erdos70.OrdinalCardinalRamsey3 (Cardinal.aleph 1).ord β n

theorem main : H1 → H2 →
    OMA.R_Erdos70_erdos_70_R2_H2_R1_H1_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro β n
  by_cases hc : Nonempty (Ordinal.{0})
  · exact @h1 β n hc
  · exact @h2 β n hc

end OMA.R_Erdos70_erdos_70_R2_H2_R1_H1_R1_H2_R1
