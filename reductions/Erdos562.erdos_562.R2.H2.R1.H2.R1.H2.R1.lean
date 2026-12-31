import OMAReductions.R_Erdos562_erdos_562_R2_H2_R1_H2_R1

-- Reduction Erdos562.erdos_562.R2.H2.R1.H2.R1.H2.R1 of step Erdos562.erdos_562.R2.H2.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos562_erdos_562_R2_H2_R1_H2_R1_H2_R1

open Combinatorics Filter Real
open scoped Asymptotics

/-- First half. -/
def H1 : Prop :=
  ∀ (r : ℕ), r % 2 = 0 → r % 2 ≠ 0 → r % 2 ≠ 0 → Odd r → 3 ≤ r →
    (fun n ↦ log^[r - 1] (hypergraphRamsey r n)) =Θ[atTop] (fun n ↦ (n : ℝ))

/-- Second half. -/
def H2 : Prop :=
  ∀ (r : ℕ), r % 2 ≠ 0 → r % 2 ≠ 0 → r % 2 ≠ 0 → Odd r → 3 ≤ r →
    (fun n ↦ log^[r - 1] (hypergraphRamsey r n)) =Θ[atTop] (fun n ↦ (n : ℝ))

theorem main : H1 → H2 →
    OMA.R_Erdos562_erdos_562_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro r
  by_cases hc : r % 2 = 0
  · exact @h1 r hc
  · exact @h2 r hc

end OMA.R_Erdos562_erdos_562_R2_H2_R1_H2_R1_H2_R1
