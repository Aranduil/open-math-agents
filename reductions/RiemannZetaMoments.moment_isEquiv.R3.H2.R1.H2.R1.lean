import OMAReductions.R_RiemannZetaMoments_moment_isEquiv_R3_H2_R1

-- Reduction RiemannZetaMoments.moment_isEquiv.R3.H2.R1.H2.R1 of step RiemannZetaMoments.moment_isEquiv.R3.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_RiemannZetaMoments_moment_isEquiv_R3_H2_R1_H2_R1

open RiemannZetaMoments
open Complex Filter Real
open scoped Asymptotics Nat

/-- First half. -/
def H1 : Prop :=
  ∀ (k : ℕ), k % 2 = 0 → k % 2 ≠ 0 → k % 2 ≠ 0 → ∃ c > (0 : ℝ),
    moment k ~[atTop] fun T ↦ c * T.log ^ (k ^ 2)

/-- Second half. -/
def H2 : Prop :=
  ∀ (k : ℕ), k % 2 ≠ 0 → k % 2 ≠ 0 → k % 2 ≠ 0 → ∃ c > (0 : ℝ),
    moment k ~[atTop] fun T ↦ c * T.log ^ (k ^ 2)

theorem main : H1 → H2 →
    OMA.R_RiemannZetaMoments_moment_isEquiv_R3_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k
  by_cases hc : k % 2 = 0
  · exact @h1 k hc
  · exact @h2 k hc

end OMA.R_RiemannZetaMoments_moment_isEquiv_R3_H2_R1_H2_R1
