-- corrects: mo-378439
import Mathlib

/-!
# Harmonic functions in upper half plane

Source: https://mathoverflow.net/questions/378439
Credit: @pankajarm

The source takes `f ∈ L²(ℝ)` and the classical solution `u` of the Dirichlet problem `Δu = 0` on the upper
half plane `ℍ⁺`, `u = f` on `∂ℍ⁺ = ℝ`, that is, the Poisson integral of `f`, and asks which Sobolev space is
the right one for `u`. The problem text wants a function space on `ℍ⁺`, a proof that `u` belongs to it with
norm controlled by `‖f‖` in `L²`, and preferably a proof that it is optimal.

Answer: the Sobolev space of order `1/2`, in the homogeneous form on all of `ℍ⁺` and in the usual
(inhomogeneous) form `H^{1/2}` on every strip `0 < y < T`. Here the Sobolev space of order `s ∈ (0, 1)` on an
open set `Ω` of the plane is the Sobolev-Slobodeckij space, whose squared seminorm is
`∫_Ω ∫_Ω |u(z) - u(w)|² / |z - w|^(2 + 2s) dw dz`; the squared norm of `H^s(Ω)` is this quantity plus
`∫_Ω |u|²`. The theorem below states the following.

* For every real `f ∈ L²(ℝ)` the Poisson integral `u` is harmonic on `ℍ⁺`. That it takes the boundary
  value `f` in the `L²` sense (`u(·, y) → f` in `L²(ℝ)` as `y → 0+`; a general `f ∈ L²` has no pointwise
  values) is not stated here, because it is already proved in Lean elsewhere (see Earlier work).
* Membership with norm control: there is one constant `0 < C < ∞` such that for every `f ∈ L²(ℝ)` the squared
  seminorm of order `1/2` of `u` over `ℍ⁺` is exactly `C ‖f‖²`. So the norms are equivalent, not only
  bounded. Moreover `∫ |u|² ≤ T ‖f‖²` over the strip `0 < y < T`, so `u ∈ H^{1/2}` of each strip.
* The homogeneous form is needed on all of `ℍ⁺`: for some `f ∈ L²(ℝ)` the integral of `|u|²` over `ℍ⁺` is
  infinite.
* The order `1/2` is optimal: for `1/2 < s < 1` there is, for every `T > 0`, an `f ∈ L²(ℝ)` whose `u` has
  infinite seminorm of order `s` already over the strip `0 < y < T`, and for `0 < s < 1/2` there is an
  `f ∈ L²(ℝ)` whose `u` has infinite seminorm of order `s` over `ℍ⁺`.

The former edition only stated that the single function `u(x, y) = y` is harmonic, vanishes for `y = 0` and
is `1` for `y = 1`. No boundary function `f`, no Poisson integral and no Sobolev space occurred in it.

Scope. Optimality is stated as optimality of the order `s`, together with the equality of norms. The theorem
does not state the converse representation, that each harmonic function on `ℍ⁺` with finite seminorm of order
`1/2` is a constant plus the Poisson integral of a function in `L²(ℝ)`.

Conventions. The plane is `ℂ` with Lebesgue measure and `z = x + i y`. All squared norms are integrals with
values in `[0, ∞]`, so "infinite" is the value `∞` and nothing is lost by a default value. The diagonal
`z = w` of the double integral is a null set. `u` is only used at points with `y > 0`.

Earlier work. The boundary condition in `L²` is already in Lean: Google DeepMind's formal-papers library,
file `PaperLib/Analysis/Complex/PoissonKernelUHP.lean`, theorem `tendsto_poissonConv_L2`
(`u(·, y) → f` in `L²(ℝ)` as `y → 0+` for complex `f ∈ L²(ℝ)`, with the same Poisson kernel), so it is left
out of the theorem below and not claimed.
PythonProgrammer77 (comment of 2026-12-27 on review issue #190208 of the open-math-agents
repository) gave a written argument and a short Lean file `PoissonBoundary.lean` with one-dimensional
exponential integrals, without the Poisson integral or the Sobolev norm.
Two comments on the MathOverflow page (2020-12-09) already contain the main ideas: Giorgio Metafune noted
that the `L²` norm of `u(·, t)` is at most that of `f` and that `u` is not in `L²` of the half plane, and
Romain Gicquaud noted that the trace is ill-defined at `s = 1/2`, so classical Sobolev spaces do not fit
and anisotropic ones might. This edition claims only its formulation and the Lean proof.
-/

namespace OMA.S_mo_378439_c2

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

/-- The Poisson integral `u(x + i y) = (1/π) ∫ y / ((x - t)² + y²) f(t) dt` of `f`, for `y > 0`. -/
noncomputable def poisson (f : ℝ → ℝ) (z : ℂ) : ℝ :=
  ∫ t : ℝ, (1 / Real.pi) * (z.im / ((z.re - t) ^ 2 + z.im ^ 2)) * f t

/-- The upper half plane `y > 0`. -/
def upperHalf : Set ℂ := {z | 0 < z.im}

/-- The strip `0 < y < T`. -/
def strip (T : ℝ) : Set ℂ := {z | 0 < z.im ∧ z.im < T}

/-- The squared Sobolev-Slobodeckij (Gagliardo) seminorm of order `s` of `u` over a subset `Ω` of the plane,
`∫_Ω ∫_Ω |u(z) - u(w)|² / |z - w|^(2 + 2s) dw dz`, with values in `[0, ∞]`. -/
noncomputable def seminormSq (s : ℝ) (Ω : Set ℂ) (u : ℂ → ℝ) : ℝ≥0∞ :=
  ∫⁻ z in Ω, ∫⁻ w in Ω, ‖u z - u w‖ₑ ^ 2 / ‖z - w‖ₑ ^ (2 + 2 * s)

theorem main :
    (∀ f : ℝ → ℝ, MemLp f 2 →
      InnerProductSpace.HarmonicOnNhd (poisson f) upperHalf) ∧
    (∃ C : ℝ≥0, 0 < C ∧ ∀ f : ℝ → ℝ, MemLp f 2 →
      seminormSq (1 / 2) upperHalf (poisson f) = C * eLpNorm f 2 ^ 2) ∧
    (∀ f : ℝ → ℝ, MemLp f 2 → ∀ T : ℝ, 0 < T →
      ∫⁻ z in strip T, ‖poisson f z‖ₑ ^ 2 ≤ ENNReal.ofReal T * eLpNorm f 2 ^ 2) ∧
    (∃ f : ℝ → ℝ, MemLp f 2 ∧ ∫⁻ z in upperHalf, ‖poisson f z‖ₑ ^ 2 = ∞) ∧
    (∀ s : ℝ, 1 / 2 < s → s < 1 → ∀ T : ℝ, 0 < T →
      ∃ f : ℝ → ℝ, MemLp f 2 ∧ seminormSq s (strip T) (poisson f) = ∞) ∧
    (∀ s : ℝ, 0 < s → s < 1 / 2 →
      ∃ f : ℝ → ℝ, MemLp f 2 ∧ seminormSq s upperHalf (poisson f) = ∞) := by
  sorry

end OMA.S_mo_378439_c2
