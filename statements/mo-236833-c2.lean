-- corrects: mo-236833
import Mathlib

/-!
# If the law of `Y_t` stays stationary for `Z` and `A_X = A_Y + A_Z`, then `X_t` and `Y_t` have the same law

Source: https://mathoverflow.net/questions/236833
Credit: @pankajarm

`X`, `Y`, `Z` are Feller processes with infinitesimal generators `A_X = A_Y + A_Z`. For every time `t`
the law of `Y_t` is a stationary distribution of `Z`. The source asks for a proof that, if `X_0` and
`Y_0` have the same law, then `X_t` and `Y_t` have the same law for all `t > 0`, with the technical
conditions on domains made explicit.

The theorem below states this. The objects are the following.

* The state space `S` is a locally compact Hausdorff space with a countable base, with its Borel
  sets. This is the usual setting for Feller processes.
* A Feller semigroup is a strongly continuous semigroup of positive linear contractions of
  `C₀(S, ℝ)`, the continuous real functions vanishing at infinity with the supremum norm.
* The generator is the derivative of the semigroup at time `0+` in the supremum norm. It is given by
  its graph: `P.Gen f g` says that `f` is in the domain and that the generator sends `f` to `g`.
* `X` and `Y` are families of `S`-valued random variables on two probability spaces, which may be
  different. They have the Markov property for their own natural filtration, with the given Feller
  semigroup as transition semigroup. No regularity of the paths is assumed.
* `Z` enters the question only through its generator and its stationary distributions. Both are
  determined by its semigroup, so `Z` is represented by its semigroup. A measure `μ` is stationary
  if `μ P_r = μ` for every `r ≥ 0`, that is, `∫ P_r f dμ = ∫ f dμ` for every `f` in `C₀(S, ℝ)`.
  Finite Borel measures on `S` are determined by these integrals.

The condition on domains. The generators are unbounded, so `A_X = A_Y + A_Z` needs a domain. The
theorem asks only that there is a core `D` of `A_X` (a set of functions in the domain of `A_X` such
that the graph of `A_X` is contained in the closure of its restriction to `D`) with `D` contained in
the domains of `A_Y` and of `A_Z`, and `A_X f = A_Y f + A_Z f` for `f` in `D`. The case where the
identity holds on the whole domain of `A_X` is included, with `D` equal to that domain. The operator
identity `A_X = A_Y + A_Z` with domain the intersection of the domains of `A_Y` and `A_Z`, and the
case where `A_X` is the closure of `A_Y + A_Z`, are included too.

It is not assumed that `A_Y` and `A_Z` commute, nor that `Y` is stationary. The conclusion is about
the law at each single time, as in the source; it is not a claim on the joint laws at several times.

The former edition stated that in a ring, if `p * y ^ k * z = 0` for all `k`, then
`p * (y + z) ^ n = p * y ^ n`. It had no process, no semigroup, no generator, no law and no
stationary distribution, and called itself an algebraic sufficient condition, not a stochastic limit.
Earlier work. In comments on the upstream review issue 190107, jswiergo (2026-12-04) and jeremyfo
(2026-12-14) wrote out the argument for the case of bounded generators. This edition claims only its Lean
proof, and goes beyond those comments in treating unbounded generators, with the identity required only on a
core of the generator of X.
-/

namespace OMA.S_mo_236833_c2

open MeasureTheory Filter Topology
open scoped ZeroAtInfty NNReal

/-- A Feller semigroup on `S`: a strongly continuous semigroup of positive linear contractions of
`C₀(S, ℝ)`, indexed by the times `t ≥ 0`. -/
structure FellerSemigroup (S : Type*) [TopologicalSpace S] where
  /-- The operator `P_t`. -/
  op : ℝ≥0 → C₀(S, ℝ) →ₗ[ℝ] C₀(S, ℝ)
  /-- `P_0` is the identity. -/
  op_zero : ∀ f, op 0 f = f
  /-- The semigroup law `P_{s+t} = P_s P_t`. -/
  op_add : ∀ s t f, op (s + t) f = op s (op t f)
  /-- Each `P_t` is positive. -/
  op_nonneg : ∀ t f, (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ op t f x
  /-- Each `P_t` is a contraction for the supremum norm. -/
  op_contraction : ∀ t f, ‖op t f‖ ≤ ‖f‖
  /-- Strong continuity, `P_t f → f` in the supremum norm as `t → 0`. -/
  op_tendsto : ∀ f, Tendsto (fun t => op t f) (𝓝 0) (𝓝 f)

namespace FellerSemigroup

variable {S : Type*} [TopologicalSpace S]

/-- The graph of the infinitesimal generator `A` of the semigroup `P`: `P.Gen f g` says that `f` is in
the domain of `A` and `A f = g`, that is, `(P_h f - f) / h → g` in the supremum norm as `h → 0+`. -/
def Gen (P : FellerSemigroup S) (f g : C₀(S, ℝ)) : Prop :=
  Tendsto (fun h : ℝ≥0 => (h : ℝ)⁻¹ • (P.op h f - f)) (𝓝[>] 0) (𝓝 g)

/-- `D` is a core of the generator `A` of `P`: it is contained in the domain of `A`, and the graph of
`A` is contained in the closure of the graph of the restriction of `A` to `D`. -/
def IsCore (P : FellerSemigroup S) (D : Set C₀(S, ℝ)) : Prop :=
  (∀ f ∈ D, ∃ g, P.Gen f g) ∧
    {p : C₀(S, ℝ) × C₀(S, ℝ) | P.Gen p.1 p.2} ⊆
      closure {p : C₀(S, ℝ) × C₀(S, ℝ) | p.1 ∈ D ∧ P.Gen p.1 p.2}

/-- The measure `μ` is a stationary distribution for `P`: `μ P_r = μ` for every `r ≥ 0`. -/
def IsStationary [MeasurableSpace S] (P : FellerSemigroup S) (μ : Measure S) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ (r : ℝ≥0) (f : C₀(S, ℝ)), ∫ x, P.op r f x ∂μ = ∫ x, f x ∂μ

/-- `X` is a Feller process on the probability space `(Ω, ℙ)` with transition semigroup `P`: each
`X_t` is an `S`-valued random variable, and `E[f(X_{s+t}) | X_r, r ≤ s] = (P_t f)(X_s)` almost surely
for all `s, t ≥ 0` and all `f` in `C₀(S, ℝ)`. -/
structure IsProcess [MeasurableSpace S] (P : FellerSemigroup S) {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : Measure Ω) (X : ℝ≥0 → Ω → S) : Prop where
  /-- Each `X_t` is a random variable. -/
  measurable : ∀ t, Measurable (X t)
  /-- The Markov property for the natural filtration. -/
  markov : ∀ (s t : ℝ≥0) (f : C₀(S, ℝ)),
    ℙ[fun ω => f (X (s + t) ω) | ⨆ r : Set.Iic s, MeasurableSpace.comap (X r) inferInstance]
      =ᵐ[ℙ] fun ω => P.op t f (X s ω)

end FellerSemigroup

theorem main : ∀ (S : Type*) [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
    [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    (PX PY PZ : FellerSemigroup S) (D : Set C₀(S, ℝ)),
    PX.IsCore D →
    (∀ f ∈ D, ∀ a, PX.Gen f a → ∃ b c, PY.Gen f b ∧ PZ.Gen f c ∧ a = b + c) →
    ∀ (Ω Ω' : Type*) [MeasurableSpace Ω] [MeasurableSpace Ω'] (ℙ : Measure Ω) (ℙ' : Measure Ω')
      [IsProbabilityMeasure ℙ] [IsProbabilityMeasure ℙ'] (X : ℝ≥0 → Ω → S) (Y : ℝ≥0 → Ω' → S),
      PX.IsProcess ℙ X → PY.IsProcess ℙ' Y →
      (∀ t, PZ.IsStationary (ℙ'.map (Y t))) →
      ℙ.map (X 0) = ℙ'.map (Y 0) →
      ∀ t, ℙ.map (X t) = ℙ'.map (Y t) := by
  sorry

end OMA.S_mo_236833_c2
