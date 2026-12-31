import OMAReductions.R_Erdos660_erdos_660_R1_H2_R1_H2_R1

-- Reduction Erdos660.erdos_660.R1.H2.R1.H2.R1.H2.R1 of step Erdos660.erdos_660.R1.H2.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos660_erdos_660_R1_H2_R1_H2_R1_H2_R1

open scoped EuclideanGeometry Classical
open OMA.R_Erdos660_erdos_660_R1_H2_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (L : ℕ), L % 2 = 0 → L % 2 ≠ 0 → 1 ≤ L → ∃ N : ℕ, ∀ P : Finset ℝ³, N ≤ P.card →
    Erdos660.IsPolyhedronVertices P →
    L * (∑ r ∈ distanceSet P,
      ((P.offDiag.filter (fun p => dist p.1 p.2 = r)).card - 2 * P.card)) ≤
      P.card * P.card

/-- Second half. -/
def H2 : Prop :=
  ∀ (L : ℕ), L % 2 ≠ 0 → L % 2 ≠ 0 → 1 ≤ L → ∃ N : ℕ, ∀ P : Finset ℝ³, N ≤ P.card →
    Erdos660.IsPolyhedronVertices P →
    L * (∑ r ∈ distanceSet P,
      ((P.offDiag.filter (fun p => dist p.1 p.2 = r)).card - 2 * P.card)) ≤
      P.card * P.card

theorem main : H1 → H2 →
    OMA.R_Erdos660_erdos_660_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro L
  by_cases hc : L % 2 = 0
  · exact @h1 L hc
  · exact @h2 L hc

end OMA.R_Erdos660_erdos_660_R1_H2_R1_H2_R1_H2_R1
