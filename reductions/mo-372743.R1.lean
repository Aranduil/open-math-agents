import OMAStatements.S_mo_372743

-- Reduction mo-372743.R1 of Are there zeros of $\zeta(s)-\zeta(2s)$ on $\Re(s)=1$?
-- Credit: @adavidzh

namespace OMA.R_mo_372743_R1
open OMA.S_mo_372743
open Complex

/-- First half. -/
def H1 : Prop :=
  ∀ (t : ℝ), t < 0 → t ≠ 0 →
    riemannZeta (1 + t * I) - riemannZeta (2 * (1 + t * I)) ≠ 0

/-- Second half. -/
def H2 : Prop :=
  ∀ (t : ℝ), ¬ (t < 0) → t ≠ 0 →
    riemannZeta (1 + t * I) - riemannZeta (2 * (1 + t * I)) ≠ 0

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_372743.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro t
  by_cases hc : t < 0
  · exact @h1 t hc
  · exact @h2 t hc

end OMA.R_mo_372743_R1
