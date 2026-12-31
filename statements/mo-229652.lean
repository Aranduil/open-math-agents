import Mathlib

/-! # Support vectors and relative modular operator
Source: https://mathoverflow.net/questions/229652

The support inequality in question, for vectors without additional hypotheses.
-/
namespace OMA.S_mo_229652

/-- The least projection in `M` fixing `ξ`. For projections `p,q`, the order
`p ≤ q` is expressed by `q * p = p` (inclusion of their ranges). -/
def IsSupport {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) (ξ : H) (p : H →L[ℂ] H) : Prop :=
  p ∈ M ∧ IsStarProjection p ∧ p ξ = ξ ∧
    ∀ q : H →L[ℂ] H, q ∈ M → IsStarProjection q → q ξ = ξ → q * p = p

theorem main : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) (ξ ζ : H) (p q r : H →L[ℂ] H),
    IsSupport M ξ p → IsSupport M ζ q → IsSupport M (ξ + ζ) r →
    r * p = p ∧ r * q = q := by sorry

end OMA.S_mo_229652
