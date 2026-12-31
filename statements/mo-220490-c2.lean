-- corrects: mo-220490
import Mathlib

/-!
# Is the sum of spectral projections a projection?

Source: https://mathoverflow.net/questions/220490
Credit: @pankajarm

The question: let T be a closed operator on a Hilbert space with discrete spectrum. For
spectral points λ_1, ..., λ_n one defines the spectral projection

  P_{λ_1, ..., λ_n} = 1/(2πi) ∮_γ (T - z)⁻¹ dz,

where γ is a smooth curve encircling λ_1, ..., λ_n and no other point of the spectrum.
Splitting γ into n curves, each encircling one λ_i only, suggests that

  P_{λ_1, ..., λ_n} = P_{λ_1} + ... + P_{λ_n}.

The question asks whether this equation is true.

The answer stated here is yes, for every such operator, every finite set of spectral points
and every choice of the curves.

How the notions of the question are written here.

* The operator T is a partially defined linear map on a complex Hilbert space H with closed
  graph. It need not be bounded, densely defined or normal.
* A bounded operator R on H is the resolvent of T at z if R maps H into the domain of T,
  (T - z) R x = x for all x in H and R (T - z) x = x for all x in the domain. The spectrum is
  the set of all z at which there is no resolvent, and (T - z)⁻¹ is the resolvent where there
  is one.
* Discrete spectrum is used only in the form that every point of the spectrum is isolated in
  the spectrum. Nothing is assumed on multiplicities, and the points need not be eigenvalues,
  so the statement covers more than the question asks.
* A curve is a continuously differentiable map γ from the real line to the complex plane,
  followed over the interval [0, 1], with γ(0) = γ(1). It need not be simple. That γ encircles
  the set S and no other point of the spectrum means that γ does not meet the spectrum, that
  its winding number around each spectral point in S is 1, and that its winding number around
  every other spectral point is 0. The winding number around w is 1/(2πi) ∮_γ dz/(z - w).
  A positively oriented circle or simple closed curve with exactly the points of S inside is
  of this kind.
* The integral of an operator valued function along γ is the Bochner integral of
  γ'(t) F(γ(t)) over [0, 1] in the Banach space of bounded operators on H.

The integrand is (T - z)⁻¹ as in the question. With (z - T)⁻¹, the more common convention,
both sides change sign and the equation is the same.

Earlier work: the page has no accepted answer. Its one answer treats compact self-adjoint
operators and says that it is not sure of the general case. In the comments on the question,
Michael Renardy says that this is the deformation theorem for complex contour integration, and
M. González says that for finite sums and a closed operator on a complex Banach space the
formula is valid in general, as a consequence of the properties of the analytic functional
calculus, with a reference to Theorem 9.1 in Chapter V of A. E. Taylor and D. C. Lay,
Introduction to Functional Analysis, 2nd edition, Wiley 1980. So the answer yes is known. The
proof given for this statement does not use the functional calculus. It shows that the
resolvent is holomorphic off the spectrum and then proves the residue theorem for closed curves
with given winding numbers, by removing the singular points inside a large disc one at a time.

The former edition stated only that the sum of two idempotent complex matrices P and Q is
idempotent if and only if PQ + QP = 0, which does not involve the contour integrals.
-/

namespace OMA.S_mo_220490_c2

open scoped Real

/-- `R` is the resolvent of `T` at `z`: a bounded operator on `H` with values in the domain
of `T` that is a two-sided inverse of `T - z`. -/
def IsResolventAt {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →ₗ.[ℂ] H) (z : ℂ) (R : H →L[ℂ] H) : Prop :=
  (∀ x : H, ∃ h : R x ∈ T.domain, T ⟨R x, h⟩ - z • R x = x) ∧
    ∀ x : T.domain, R (T x - z • (x : H)) = x

/-- The spectrum of `T`: all `z` at which `T - z` has no bounded inverse. -/
def opSpectrum {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →ₗ.[ℂ] H) : Set ℂ :=
  {z | ¬ ∃ R : H →L[ℂ] H, IsResolventAt T z R}

open Classical in
/-- The resolvent `(T - z)⁻¹`, with the value `0` on the spectrum. -/
noncomputable def resolvent {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →ₗ.[ℂ] H) (z : ℂ) : H →L[ℂ] H :=
  if h : ∃ R : H →L[ℂ] H, IsResolventAt T z R then Classical.choose h else 0

/-- The integral of `F` along the curve `γ`, followed over `[0, 1]`. -/
noncomputable def contourIntegral {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (γ : ℝ → ℂ) (F : ℂ → E) : E :=
  ∫ t in (0 : ℝ)..1, deriv γ t • F (γ t)

open Classical in
/-- `γ` is a closed continuously differentiable curve that does not meet `σ`, winds once
around each point of `σ` that lies in `S` and does not wind around the other points of `σ`. -/
def Encircles (γ : ℝ → ℂ) (σ S : Set ℂ) : Prop :=
  ContDiff ℝ 1 γ ∧ γ 0 = γ 1 ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∉ σ) ∧
    ∀ w ∈ σ, contourIntegral γ (fun z => (z - w)⁻¹) =
      if w ∈ S then 2 * (π : ℂ) * Complex.I else 0

/-- The spectral projection of the question: `1/(2πi)` times the integral of `(T - z)⁻¹`
along `γ`. -/
noncomputable def spectralProjection {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →ₗ.[ℂ] H) (γ : ℝ → ℂ) : H →L[ℂ] H :=
  (2 * (π : ℂ) * Complex.I)⁻¹ • contourIntegral γ (resolvent T)

theorem main : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →ₗ.[ℂ] H), T.IsClosed →
    (∀ z ∈ opSpectrum T, ∃ ε > 0, ∀ w ∈ opSpectrum T, dist w z < ε → w = z) →
    ∀ (S : Finset ℂ), (S : Set ℂ) ⊆ opSpectrum T →
    ∀ (γ : ℝ → ℂ) (δ : ℂ → ℝ → ℂ),
      Encircles γ (opSpectrum T) (S : Set ℂ) →
      (∀ μ ∈ S, Encircles (δ μ) (opSpectrum T) {μ}) →
      spectralProjection T γ = ∑ μ ∈ S, spectralProjection T (δ μ) := by
  sorry

end OMA.S_mo_220490_c2
