import OMAReductions.R_Erdos660_erdos_660_R2_H2_R1

-- Reduction Erdos660.erdos_660.R2.H2.R1.H2.R1 of step Erdos660.erdos_660.R2.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos660_erdos_660_R2_H2_R1_H2_R1

open scoped EuclideanGeometry

/-- First half. -/
def H1 : Prop :=
  ∀ (k : ℕ), k % 2 = 0 → k % 2 ≠ 0 → ∀ᶠ n in Filter.atTop, ∀ P : Finset ℝ³,
    P.card = n → Erdos660.IsPolyhedronVertices P → k * n ≤ 2 * (k + 1) * distinctDistances P

/-- Second half. -/
def H2 : Prop :=
  ∀ (k : ℕ), k % 2 ≠ 0 → k % 2 ≠ 0 → ∀ᶠ n in Filter.atTop, ∀ P : Finset ℝ³,
    P.card = n → Erdos660.IsPolyhedronVertices P → k * n ≤ 2 * (k + 1) * distinctDistances P

theorem main : H1 → H2 →
    OMA.R_Erdos660_erdos_660_R2_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k
  by_cases hc : k % 2 = 0
  · exact @h1 k hc
  · exact @h2 k hc

end OMA.R_Erdos660_erdos_660_R2_H2_R1_H2_R1
