import OMAReductions.R_Erdos282_erdos_282_R2_H2_R1

-- Reduction Erdos282.erdos_282.R2.H2.R1.H2.R1 of step Erdos282.erdos_282.R2.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos282_erdos_282_R2_H2_R1_H2_R1

open Filter Erdos282

/-- First half. -/
def H1 : Prop :=
  ∀ {x : ℚ}, Nonempty (ℚ) → x ∈ Set.Ioo 0 1 → x.den % 4 = 3 → x.den % 8 ≠ 3 →
    greedyUnitFractionRem { n | Odd n } x =ᶠ[atTop] 0

/-- Second half. -/
def H2 : Prop :=
  ∀ {x : ℚ}, ¬ Nonempty (ℚ) → x ∈ Set.Ioo 0 1 → x.den % 4 = 3 → x.den % 8 ≠ 3 →
    greedyUnitFractionRem { n | Odd n } x =ᶠ[atTop] 0

theorem main : H1 → H2 →
    OMA.R_Erdos282_erdos_282_R2_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro x
  by_cases hc : Nonempty (ℚ)
  · exact @h1 x hc
  · exact @h2 x hc

end OMA.R_Erdos282_erdos_282_R2_H2_R1_H2_R1
