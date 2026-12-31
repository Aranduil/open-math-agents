-- corrects: mo-93995
import Mathlib

/-!
# Approximate point spectrum inside the boundary of a spectrum with interior

Source: https://mathoverflow.net/questions/93995
Credit: @pankajarm

For a bounded linear operator `T` on a complex Hilbert space `H`, the approximate point
spectrum `σ_ap(T)` is the set of `λ ∈ ℂ` for which there is a sequence of unit vectors `u n`
with `‖(T - λ) (u n)‖ → 0`. The question recalls that `σ_ap(T)` always contains the topological
boundary `∂σ(T)` of the spectrum `σ(T)`, and asks: can we have `σ_ap(T) ⊂ ∂σ(T)`?

When `σ(T)` has empty interior the answer is immediate, because then `σ(T) = ∂σ(T)` (for
example `T = 0`, or any self-adjoint operator). The question has content when the spectrum has
interior points: can the approximate point spectrum avoid all of them?

The answer stated here is yes. There is a bounded operator `T` on the complex Hilbert space
`ℓ²(ℕ)` whose spectrum has nonempty interior and whose approximate point spectrum is contained
in the boundary of its spectrum. Together with the fact recalled in the question this gives
`σ_ap(T) = ∂σ(T) ≠ σ(T)`; the theorem itself states only the inclusion asked about and the
nonempty interior.

Conventions: `ℓ²(ℕ)` is `lp (fun _ : ℕ => ℂ) 2`, `σ(T)` is the spectrum of `T` in the algebra of
bounded operators, `frontier` is the topological boundary, and `approxPointSpectrum` is defined
as in the earlier edition.

The proof uses the unilateral shift: its spectrum is contained in the closed unit disc and
contains the open unit disc, and its approximate point spectrum lies on the unit circle.

The earlier edition stated only that on every nonzero complex Hilbert space some bounded
operator has `σ_ap(T) ⊆ ∂σ(T)`, which holds for `T = 0`.
-/

namespace OMA.S_mo_93995_c2

/-- The approximate point spectrum of `T`. -/
def approxPointSpectrum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) : Set ℂ :=
  {μ | ∃ u : ℕ → H, (∀ n, ‖u n‖ = 1) ∧
    Filter.Tendsto (fun n => ‖T (u n) - μ • u n‖) Filter.atTop (nhds 0)}

/-- On `ℓ²(ℕ)` some bounded operator has a spectrum with nonempty interior and its approximate
point spectrum contained in the boundary of its spectrum. -/
theorem main :
    ∃ T : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2,
      (interior (spectrum ℂ T)).Nonempty ∧ approxPointSpectrum T ⊆ frontier (spectrum ℂ T) := by
  sorry

end OMA.S_mo_93995_c2
