import FormalConjectures.Paper.RiemannZetaMoments

-- Reduction RiemannZetaMoments.moment_isEquiv-122.R1 of Moments of the Riemann zeta function on the critical line — moment isEquivₖ
-- Credit: @adavidzh

namespace OMA.R_RiemannZetaMoments_moment_isEquiv_122_R1
open RiemannZetaMoments
open Complex Filter Real
open scoped Asymptotics Nat

/-- First half. -/
def H1 : Prop :=
  ∀ (k : ℕ), k % 2 = 0 → moment k ~[atTop]
    fun T ↦ (arithmeticFactor k * ∏ j ∈ Finset.range k, (j ! : ℝ) / (j + k) !) *
      T.log ^ (k ^ 2)

/-- Second half. -/
def H2 : Prop :=
  ∀ (k : ℕ), k % 2 ≠ 0 → moment k ~[atTop]
    fun T ↦ (arithmeticFactor k * ∏ j ∈ Finset.range k, (j ! : ℝ) / (j + k) !) *
      T.log ^ (k ^ 2)

theorem main : H1 → H2 →
    type_of% @RiemannZetaMoments.moment_isEquivₖ := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k
  by_cases hc : k % 2 = 0
  · exact @h1 k hc
  · exact @h2 k hc

end OMA.R_RiemannZetaMoments_moment_isEquiv_122_R1
