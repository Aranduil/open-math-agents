import OMAReductions.R_Erdos667_erdos_667_R3_H2_R1

-- Reduction Erdos667.erdos_667.R3.H2.R1.H2.R1 of step Erdos667.erdos_667.R3.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos667_erdos_667_R3_H2_R1_H2_R1

open Erdos667
open SimpleGraph Filter
open Classical in

/-- First half. -/
def H1 : Prop :=
  ∀ (p : ℕ), p % 2 = 0 → p % 2 ≠ 0 → p % 2 ≠ 0 → StrictMonoOn (c p) (Set.Icc 1 (Nat.choose (p - 1) 2 + 1))

/-- Second half. -/
def H2 : Prop :=
  ∀ (p : ℕ), p % 2 ≠ 0 → p % 2 ≠ 0 → p % 2 ≠ 0 → StrictMonoOn (c p) (Set.Icc 1 (Nat.choose (p - 1) 2 + 1))

theorem main : H1 → H2 →
    OMA.R_Erdos667_erdos_667_R3_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro p
  by_cases hc : p % 2 = 0
  · exact @h1 p hc
  · exact @h2 p hc

end OMA.R_Erdos667_erdos_667_R3_H2_R1_H2_R1
