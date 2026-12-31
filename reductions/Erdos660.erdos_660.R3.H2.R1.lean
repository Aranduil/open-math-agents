import OMAReductions.R_Erdos660_erdos_660_R3

-- Reduction Erdos660.erdos_660.R3.H2.R1 of step Erdos660.erdos_660.R3.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos660_erdos_660_R3_H2_R1

open Erdos660
open scoped EuclideanGeometry

/-- First half. -/
def H1 : Prop :=
  ∀ (ε : ℝ), ε < 0 → ¬ (ε < 0) → 0 < ε → ∀ᶠ n in Filter.atTop, ∀ P : Finset ℝ³,
      P.card = n → IsPolyhedronVertices P →
      (1 - ε) * ((n : ℝ) / 2) ≤ (distinctDistances P : ℝ)

/-- Second half. -/
def H2 : Prop :=
  ∀ (ε : ℝ), ¬ (ε < 0) → ¬ (ε < 0) → 0 < ε → ∀ᶠ n in Filter.atTop, ∀ P : Finset ℝ³,
      P.card = n → IsPolyhedronVertices P →
      (1 - ε) * ((n : ℝ) / 2) ≤ (distinctDistances P : ℝ)

theorem main : H1 → H2 →
    OMA.R_Erdos660_erdos_660_R3.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro ε
  by_cases hc : ε < 0
  · exact @h1 ε hc
  · exact @h2 ε hc

end OMA.R_Erdos660_erdos_660_R3_H2_R1
