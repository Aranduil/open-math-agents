import OMAReductions.R_Erdos19_erdos_19_R3_H2_R1

-- Reduction Erdos19.erdos_19.R3.H2.R1.H3.R1 of step Erdos19.erdos_19.R3.H2.R1.H3
-- Credit: @adavidzh

open Erdos19

namespace OMA.R_Erdos19_erdos_19_R3_H2_R1_H3_R1


/-- First half. -/
def H1 : Prop :=
  ∀ (V : Type) (n : ℕ) (C : EFLConfig V n), Nonempty V → 13 ≤ n → C.graph.chromaticNumber = n

/-- Second half. -/
def H2 : Prop :=
  ∀ (V : Type) (n : ℕ) (C : EFLConfig V n), ¬ Nonempty V → 13 ≤ n → C.graph.chromaticNumber = n

theorem main : H1 → H2 →
    OMA.R_Erdos19_erdos_19_R3_H2_R1.H3 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro V n C
  by_cases hc : Nonempty V
  · exact @h1 V n C hc
  · exact @h2 V n C hc

end OMA.R_Erdos19_erdos_19_R3_H2_R1_H3_R1
